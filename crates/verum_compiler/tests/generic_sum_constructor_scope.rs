//! A generic sum whose payload needs a semantic carrier (here an applied
//! `dyn` protocol) resolves its payload annotations in its own declaration
//! scope when a generic function constructs one of its cases.
use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};

#[test]
fn generic_sum_payload_resolves_in_its_declaration_scope_inside_generic_constructor_call() {
    let dir = tempfile::tempdir().unwrap();
    let core_dir = dir.path().join("core");
    std::fs::create_dir_all(core_dir.join("app")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module app;\n").unwrap();
    std::fs::write(core_dir.join("app/mod.vr"), "module core.app;\npublic module app;\npublic mount .app.{Model, run};\n").unwrap();
    std::fs::write(
        core_dir.join("app/app.vr"),
        r#"
module core.app.app;

public type Maybe<T> is None | Some(T);
public type Command<Msg> is Nothing | Send(Msg);

public type AppMessage<Msg> is
    | User(Msg)
    | Quit;

public type Model is protocol {
    type Msg;
    fn init(@noescape &self) -> Command<Self.Msg> {
        Command.Nothing
    }
    fn update(@noescape &mut self, msg: Self.Msg) -> Command<Self.Msg>;
};

public type AppFuture<Msg> is protocol {
    fn poll_msg(&mut self) -> Maybe<Msg>;
};

type AppWork<Msg> is
    | Cmd(Command<Msg>)
    | FutureWork(&unsafe dyn AppFuture<Msg>)
    | Timer(Int, fn() -> Msg, Bool);

type AppNode<Msg> is {
    parent: Int,
    work: AppWork<Msg>,
};

type AppStepOutcome<Msg> is
    | Idle
    | Quit
    | Message(Msg);

type AppPlan<Msg> is {
    node: AppNode<Msg>,
    complete: Bool,
};

implement<Msg> AppPlan<Msg> {
    fn new(work: AppWork<Msg>) -> AppPlan<Msg> {
        AppPlan { node: AppNode { parent: -1, work: work }, complete: false }
    }
    fn is_done(@noescape &self) -> Bool {
        self.complete
    }
    fn step(@noescape &mut self, now: Int) -> AppStepOutcome<Msg> {
        if now > 0 { self.complete = true; return AppStepOutcome.Idle; }
        AppStepOutcome.Quit
    }
}

fn run_loop<M: Model>(mut model: M) -> Int {
    let mut active: AppPlan<M.Msg> = AppPlan {
        node: AppNode { parent: -1, work: AppWork.Cmd(model.init()) },
        complete: false,
    };
    let other = AppPlan.new(AppWork.Cmd(model.init()));
    let _ = other.is_done();
    if active.complete { 1 } else { 0 }
}

public fn run<M: Model>(model: M) -> Int {
    run_loop(model)
}
"#,
    )
    .unwrap();
    let output = dir.path().join("repro.vbca");
    let mut session = Session::new(CompilerOptions { input: core_dir.join("mod.vr"), ..Default::default() });
    let result = CompilationPipeline::new_core(&mut session, CoreConfig::new(&core_dir).with_output(&output))
        .compile_core();
    match result {
        Ok(r) => assert!(r.errors.is_empty(), "{:?}", r.errors),
        Err(e) => panic!("{e:?}"),
    }
}
