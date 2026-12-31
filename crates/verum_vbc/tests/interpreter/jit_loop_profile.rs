use super::summarize;

#[test]
fn all_six_instruction_layouts_match_inclusive_intervals_and_live_ins() {
    const N: usize = 6;
    // Every instruction can be straight-line, target any slot, or exit.
    // Include forward targets marked as backedges to exercise the old clamp.
    let live: [u64; N * 2] = core::array::from_fn(|i| 1u64 << ((i * 11 + 63) & 63));
    for layout in 0..(N + 2).pow(N as u32) {
        let mut bits = layout;
        let edges: [_; N] = core::array::from_fn(|_| {
            let target = bits % (N + 2);
            bits /= N + 2;
            (target <= N).then_some(target)
        });
        let mut expected = [1u32; N];
        let mut union = [0u64; 2];
        for (pc, &target) in edges.iter().enumerate() {
            if let Some(t) = target.filter(|&t| t < N) {
                for score in &mut expected[t.min(pc)..=pc] {
                    *score = (*score * 8).min(4096);
                }
                for r in 0..128 {
                    let mask = 1u64 << (r & 63);
                    if live[t * 2 + r / 64] & mask != 0 {
                        union[r / 64] |= mask;
                    }
                }
            }
        }
        let mut scores = [0; N];
        let mut headers = [0; 2];
        let found = summarize(&mut scores, |i| edges[i], 2, &live, &mut headers);
        assert_eq!(found, expected != [1; N], "{edges:?}");
        assert_eq!(scores, expected, "{edges:?}");
        assert_eq!(headers, union, "{edges:?}");
    }
}

#[test]
fn shared_header_counts_every_branch_and_retains_unknown_registers() {
    let mut weights = [0; 8];
    let mut headers = [0; 2];
    let live = [1, 0x8000_0000_0000_0001, 2, 4, 8, 16, 32, 64];
    assert!(summarize(
        &mut weights,
        |i| (2..7).contains(&i).then_some(1),
        1,
        &live,
        &mut headers,
    ));
    assert_eq!(weights, [1, 4096, 4096, 4096, 512, 64, 8, 1]);
    assert_eq!(headers, [live[1], u64::MAX]);
}

#[test]
fn deep_nest_unwinds_from_saturation_in_one_visit_per_instruction() {
    const N: usize = 8192;
    let mut weights = [0; N];
    let mut visits = 0;
    assert!(summarize(
        &mut weights,
        |i| {
            visits += 1;
            (i >= N / 2).then_some(N - 1 - i)
        },
        0,
        &[],
        &mut [],
    ));
    assert_eq!(visits, N);
    assert_eq!(&weights[..4], &[8, 64, 512, 4096]);
    assert!(weights[3..N - 3].iter().all(|&w| w == 4096));
    assert_eq!(&weights[N - 4..], &[4096, 512, 64, 8]);
}

#[test]
fn empty_program_never_queries_a_branch() {
    assert!(!summarize(&mut [], |_| unreachable!(), 0, &[], &mut []));
}
