use super::{Test, file_batches};

fn row(name: &str, file: &str) -> Test {
    Test {
        name: name.into(),
        file: file.into(),
        ignored: false,
        ignore_reason: None,
        property: None,
        case_args: None,
        fn_name: None,
        declaration: Err("discovery fixture".into()),
        should_panic: None,
    }
}

#[test]
fn t6838_file_jobs_preserve_discovery_order_and_exact_rows() {
    let first = row("shared", "z.vr");
    let second = row("shared", "a.vr");
    let third = row("after", "z.vr");
    assert!(file_batches(&[]).is_none());
    assert!(file_batches(&[&first, &third]).is_none());
    let jobs = file_batches(&[&first, &second, &third]).unwrap();
    assert_eq!(jobs.len(), 2);
    assert_eq!((jobs[0].len(), jobs[1].len()), (2, 1));
    assert!(std::ptr::eq(jobs[0][0], &first));
    assert!(std::ptr::eq(jobs[0][1], &third));
    assert!(std::ptr::eq(jobs[1][0], &second));
}

#[test]
fn t6838_file_jobs_bound_nested_rayon_even_with_one_interpreted_case() {
    let serial = super::dispatch_pool(1, true).unwrap().unwrap();
    assert_eq!(serial.install(rayon::current_num_threads), 1);
    assert!(super::dispatch_pool(1, false).unwrap().is_none());
    let parallel = super::dispatch_pool(2, false).unwrap().unwrap();
    assert_eq!(parallel.install(rayon::current_num_threads), 2);
}

#[cfg(any(unix, windows))]
#[test]
fn t6838_file_jobs_do_not_retry_each_case_after_failed_admission() {
    use super::{TestResult, interp_batch_results};
    #[cfg(unix)]
    use std::os::unix::process::ExitStatusExt;
    #[cfg(windows)]
    use std::os::windows::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    use std::time::{Duration, Instant};

    let a = row("a", "unit.vr");
    let b = row("b", "unit.vr");
    let mut out = Output {
        #[cfg(unix)]
        status: ExitStatus::from_raw(1 << 8),
        #[cfg(windows)]
        status: ExitStatus::from_raw(1),
        stdout: Default::default(),
        stderr: b"all slots busy".to_vec(),
    };
    let rows = interp_batch_results(&[&a, &b], &out, Instant::now(), |_| panic!("retry"));
    assert_eq!(rows.len(), 2);
    for ((name, result), expected) in rows.into_iter().zip(["a", "b"]) {
        assert_eq!(name.as_str(), expected);
        assert!(matches!(
            result,
            TestResult::Fail { exit_code: Some(1), stderr, .. } if stderr == "all slots busy"
        ));
    }
    // Same status after dispatch. Missing cases must still be isolated.
    out.stdout = br#"{"event":"suite"}"#.to_vec();
    let mut retries = 0;
    let rows = interp_batch_results(&[&a, &b], &out, Instant::now(), |_| {
        retries += 1;
        TestResult::Pass {
            duration: Duration::ZERO,
            stdout: Default::default(),
            stderr: Default::default(),
        }
    });
    assert_eq!(retries, 2);
    assert!(rows.iter().all(|(_, r)| matches!(r, TestResult::Pass { .. })));
}
