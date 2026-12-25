use super::{DecodeSlots, bad, decode_once};
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn successful_decode_runs_once_per_slot_after_a_failed_attempt() {
    let slots = DecodeSlots::<usize>::new();
    assert!(decode_once(&slots, 2, 0, || Err(bad("bad first request"))).is_err());
    let attempts = [AtomicUsize::new(0), AtomicUsize::new(0)];
    let start = Barrier::new(4);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                start.wait();
                for (index, counter) in attempts.iter().enumerate() {
                    let decoded = decode_once(&slots, 2, index, || {
                        counter.fetch_add(1, Ordering::Relaxed);
                        std::thread::yield_now();
                        Ok(index)
                    })
                    .unwrap();
                    assert_eq!(*decoded, index);
                }
            });
        }
    });
    for counter in attempts {
        assert_eq!(counter.load(Ordering::Relaxed), 1);
    }
}
