//! Regression tests for `guarded_reference.rs` recognizing the sanctioned
//! `@intrinsic("exclusive_mut_ref", &self.owner.data)` interior-mutability
//! promotion (T5629 follow-up: prevents spurious E310 on `&self` callers of
//! `MutexGuard.deref_mut()`).

use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

const LOCK_MODULE: &str = r#"
    public type Deref is protocol {
        type Target;
        fn deref(&self) -> &Self.Target;
    };
    public type DerefMut is protocol extends Deref {
        fn deref_mut(&mut self) -> &mut Self.Target;
    };
    public type Lock<T> is {
        data: T,
    };
    public type affine LockGuard<T> is {
        lock: &Lock<T>,
    };
    implement<T> Lock<T> {
        public fn acquire(&self) -> LockGuard<T> {
            LockGuard { lock: self }
        }
    }
    implement<T> LockGuard<T> {
        fn data(&self) -> &T {
            &self.lock.data
        }
        fn data_mut(&mut self) -> &mut T {
            unsafe { @intrinsic("exclusive_mut_ref", &self.lock.data) }
        }
    }
    implement<T> Deref for LockGuard<T> {
        type Target = T;
        fn deref(&self) -> &T {
            self.data()
        }
    }
    implement<T> DerefMut for LockGuard<T> {
        fn deref_mut(&mut self) -> &mut T {
            self.data_mut()
        }
    }
"#;

const NON_AFFINE_LOCK_MODULE: &str = r#"
    public type Deref is protocol {
        type Target;
        fn deref(&self) -> &Self.Target;
    };
    public type DerefMut is protocol extends Deref {
        fn deref_mut(&mut self) -> &mut Self.Target;
    };
    public type Lock<T> is {
        data: T,
    };
    public type WeakGuard<T> is {
        lock: &Lock<T>,
    };
    implement<T> Lock<T> {
        public fn acquire(&self) -> WeakGuard<T> {
            WeakGuard { lock: self }
        }
    }
    implement<T> WeakGuard<T> {
        fn data(&self) -> &T {
            &self.lock.data
        }
        fn data_mut(&mut self) -> &mut T {
            unsafe { @intrinsic("exclusive_mut_ref", &self.lock.data) }
        }
    }
    implement<T> Deref for WeakGuard<T> {
        type Target = T;
        fn deref(&self) -> &T {
            self.data()
        }
    }
    implement<T> DerefMut for WeakGuard<T> {
        fn deref_mut(&mut self) -> &mut T {
            self.data_mut()
        }
    }
"#;

fn check(consumer: &str, modules: &[(&str, &str)]) -> List<Text> {
    let mut checker = TypeChecker::new();
    let mut registry = ModuleRegistry::new();
    for (index, (owner, source)) in modules
        .iter()
        .chain(std::iter::once(&("demo.main", consumer)))
        .enumerate()
    {
        let file_id = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file_id)
            .expect("source grammar");
        let id = ModuleId::new(index as u32);
        let path = ModulePath::from_str(owner);
        let mut module = ModuleInfo::new(id, path.clone(), ast.clone(), file_id, (*source).into());
        module.exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        registry.register(module);
    }
    checker.set_module_registry_direct(registry.clone());
    let ast = FastParser::new()
        .parse_module_str(consumer, FileId::new(modules.len() as u32))
        .expect("consumer grammar");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Mount(import) = &item.kind {
            if let Err(error) = checker.process_import(import, "demo.main", &registry) {
                errors.push(format!("{error:?}").into());
            }
        }
    }
    for item in &ast.items {
        let result = match &item.kind {
            ItemKind::Type(decl) => checker.register_type_declaration(decl),
            ItemKind::Impl(decl) => checker.register_impl_block(decl),
            ItemKind::Function(decl) => checker.register_function_signature(decl),
            _ => continue,
        };
        if let Err(error) = result {
            errors.push(format!("{error:?}").into());
        }
    }
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors
}

#[test]
fn affine_guard_using_exclusive_mut_ref_lends_through_shared_self() {
    let consumer = r#"
        mount demo.lock.{DerefMut, Lock};
        type Stats is { sum: Int, ptr: *mut Int };
        type Meter is { inner: Lock<Stats> };
        implement Meter {
            public fn observe(&self, delta: Int) {
                let mut guard = self.inner.acquire();
                let stats: &mut Stats = guard.deref_mut();
                stats.sum = stats.sum + delta;
            }
        }
    "#;
    let errors = check(consumer, &[("demo.lock", LOCK_MODULE)]);
    assert!(errors.is_empty(), "expected 0 errors, got: {errors:?}");
}

#[test]
fn affine_guard_using_exclusive_mut_ref_still_forbids_aliasing_guard_borrows() {
    let consumer = r#"
        mount demo.lock.{DerefMut, Lock};
        type Stats is { sum: Int, ptr: *mut Int };
        type Meter is { inner: Lock<Stats> };
        implement Meter {
            public fn bad(&self) {
                let mut guard = self.inner.acquire();
                let a: &mut Stats = guard.deref_mut();
                let b: &mut Stats = guard.deref_mut();
                a.sum = b.sum + 1;
            }
        }
    "#;
    let errors = check(consumer, &[("demo.lock", LOCK_MODULE)]);
    assert!(
        errors.iter().any(|e| e.contains("BorrowConflict")),
        "expected BorrowConflict for simultaneous deref_mut on same guard, got: {errors:?}"
    );
}

#[test]
fn non_affine_guard_using_exclusive_mut_ref_is_refused_on_shared_self() {
    let consumer = r#"
        mount demo.lock.{DerefMut, Lock};
        type Stats is { sum: Int, ptr: *mut Int };
        type Meter is { inner: Lock<Stats> };
        implement Meter {
            public fn bad(&self, delta: Int) {
                let mut guard = self.inner.acquire();
                let stats: &mut Stats = guard.deref_mut();
                stats.sum = stats.sum + delta;
            }
        }
    "#;
    let errors = check(consumer, &[("demo.lock", NON_AFFINE_LOCK_MODULE)]);
    assert!(
        errors.iter().any(|e| e.contains("BorrowConflict")),
        "expected BorrowConflict for non-affine guard, got: {errors:?}"
    );
}

#[test]
fn legacy_raw_pointer_guard_lends_through_shared_self() {
    let legacy = LOCK_MODULE.replace(
        r#"unsafe { @intrinsic("exclusive_mut_ref", &self.lock.data) }"#,
        "unsafe { &mut *(&self.lock.data as *const T as *mut T) }",
    );
    let consumer = r#"
        mount demo.lock.{DerefMut, Lock};
        type Stats is { sum: Int, ptr: *mut Int };
        type Meter is { inner: Lock<Stats> };
        implement Meter {
            public fn observe(&self, delta: Int) {
                let mut guard = self.inner.acquire();
                let stats: &mut Stats = guard.deref_mut();
                stats.sum = stats.sum + delta;
            }
        }
    "#;
    let errors = check(consumer, &[("demo.lock", &legacy)]);
    assert!(errors.is_empty(), "expected 0 errors for legacy guard, got: {errors:?}");
}
