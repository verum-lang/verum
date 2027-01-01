//! Exercise the solver independently of VBC decoding and the target ISA.
use super::super::verify::MAX_JIT_INSTRUCTIONS;
use super::*;

#[test]
fn all_three_row_graphs_match_a_synchronous_fixed_point() {
    // For every node, choose a fallthrough and either no target or any
    // target. Includes self-loops, diamonds, duplicate edges and fan-in.
    for mut graph in 0..512 {
        let mut flow = Flow::new(3);
        let mut edges = [[false; 3]; 3];
        for (i, row) in edges.iter_mut().enumerate() {
            let fall = graph & 1 != 0;
            let dest = (graph >> 1) & 3;
            graph >>= 3;
            if fall && i < 2 {
                row[i + 1] = true;
            }
            if dest < 3 {
                row[dest] = true;
            }
            flow.set(i, Some(i as u16), fall, (dest < 3).then_some(dest));
        }
        let reads = [2_u8, 4, 1];
        let mut expected = reads;
        loop {
            let prev = expected;
            for (i, row) in edges.iter().enumerate() {
                for (j, &edge) in row.iter().enumerate() {
                    if edge {
                        expected[i] |= prev[j] & !(1 << i);
                    }
                }
            }
            if expected == prev {
                break;
            }
        }
        let mut actual = reads;
        flow.solve(|p, i, kill| {
            let before = actual[p];
            actual[p] |= actual[i] & !(1 << kill.unwrap());
            actual[p] != before
        });
        assert_eq!(actual, expected, "edges: {edges:?}");
    }
}

#[test]
fn longest_straight_run_is_one_pass_and_a_backedge_only_revisits_its_cone() {
    let n = MAX_JIT_INSTRUCTIONS;
    let mut flow = Flow::new(n);
    for i in 0..n {
        flow.set(i, None, true, (i == n - 1).then_some(n - 3));
    }
    let mut live = List::from_elem(false, n);
    live[n - 3] = true;
    let mut visits = 0;
    flow.solve(|p, i, _| {
        visits += 1;
        let changed = live[i] && !live[p];
        live[p] |= live[i];
        changed
    });
    assert!(live.iter().all(|bit| *bit));
    assert_eq!(visits, n + 2);
}
