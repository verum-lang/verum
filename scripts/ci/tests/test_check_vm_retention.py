"""Check one-VM accounting independently of the Rust build and application sources."""

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_vm_retention as retention


PAYLOAD = "40c17b0efeaeb96abbc5ec341d32827cf5efd52cd7d72ab0b7534232012ffc56"
OUTPUT = b"fixture\xff\r\n"
STEPS = 88_902_780


def heap(live, objects, peak, count, size):
    return dict(allocated=live, object_count=objects, peak_bytes=peak,
                total_allocs=count, total_frees=count - objects, total_bytes=size,
                published_allocs=count, published_bytes=size, elided_allocs=0, elided_bytes=0,
                cbgr_validations=0, cbgr_failures=0, generation_mismatches=0,
                epoch_violations=0)


def tables(entries, capacity):
    return {name: dict(entries=entries if name == "boxed_i64" else 0,
                       capacity_bytes=capacity if name == "boxed_i64" else 0)
            for name in ("boxed_i64", "boxed_i128", "thin_refs", "fat_refs")}


def measurement(i):
    # A measured 12-entry trace. Only timing and the application's stdout are synthetic.
    after = heap(1_403_256 + i * 1_351_931, 2070 + i * 1172, 2_343_073 + i * 1_351_931,
                 1_412_624 + i * 1_411_716, 64_617_484 + i * 64_565_727)
    return dict(
        payload_blake3=PAYLOAD, entry="@script", entry_index=19152, retained_image_facts=True,
        vbc_len=9_033_177, decoded_len=22_373_207, entries=12, invocation=i + 1,
        max_instructions=1_000_000_000, cumulative_limit=1_000_000_000 + i * STEPS,
        timeout_ms_per_invocation=300_000, ctor_instructions=2665, entry_instructions=STEPS,
        load_ns=5, load_cpu_ns=10, ctors_ns=1, ctors_cpu_ns=None,
        load_phases={k: dict(elapsed_ns=1, cpu_ns=2) for k in (
            "read_and_verify", "decompress", "decode_and_validate", "prepare_dispatch", "entry_and_vm")},
        execution_ns=200 + i, execution_cpu_ns=None,
        vm_heap=dict(after_ctors=heap(50_639, 887, 50_639, 898, 51_111), after_entry=after),
        thread_value_tables=dict(after_ctors=tables(1, 32), after_entry=tables(193, 2048)),
    )


def encoded(rows):
    return b"".join(json.dumps(row).encode() + b"\n" for row in rows)


def analyze(rows, stdout=OUTPUT * 12, **kwargs):
    stderr = rows if isinstance(rows, bytes) else encoded(rows)
    return retention.analyze(io.BytesIO(stderr), io.BytesIO(stdout), OUTPUT,
                             payload_blake3=PAYLOAD, entry="@script", **kwargs)


def traced(i):
    row = measurement(i)
    row["entries"] = 2
    row["registered_shapes"] = dict(header_bytes=24)
    row["cbgr_user_census"] = {}
    row["heap_census"] = {}
    for phase, heap_stats in row["vm_heap"].items():
        objects, size = heap_stats["object_count"], heap_stats["allocated"]
        row["registered_shapes"][phase] = [[1, 0, objects - 1], [2, size - 24 * objects, 1]]
        row["cbgr_user_census"][phase] = dict(
            complete=True, dropped=0, mismatches=0, double_releases=0, release_attempts=1,
            null_releases=0, unknown_releases=1, issued_count=3, issued_bytes=48, retired_count=0,
            retired_bytes=0, live_count=3, live_bytes=48, indexed_count=3, indexed_bytes=48,
        )
        # Include one ctor batch. Each batch has a final partial turn.
        n = 1 if phase == "after_ctors" else i + 2
        run = dict(caller=1, target=2, header=40, return_pc=44, exit_pc=47, bind_paid=False,
                   requested_turns=8, projected_turns=3, full_turns=2, charged_steps=71,
                   scheduled_steps=24, carried_turns=1, forwarded_lanes=1, saved_writes=1)
        probes = [[dict(caller=1, header=45, target=2, reason="graph_call"), 2 * n],
                  [dict(caller=1, header=49, target=1, reason="graph_store_block"), n],
                  [dict(caller=1, header=12, target=1, reason="graph_indexed_load"), 3 * n],
                  [dict(caller=1, header=40, target=2, reason="batch_physical"), n]]
        first = dict(file="vm.rs", line=1, type_id=1, origin=None)
        second = dict(file="vm.rs", line=1, type_id=2,
                      origin=dict(function_id=0, pc=0, caller=None, return_pc=None))
        small = 24 * (objects - 1)
        row["heap_census"][phase] = dict(
            complete=True, live_objects=objects, tracked_objects=objects,
            live_bytes=size, tracked_bytes=size, dropped=0, mismatches=0,
            iteration_losses=0, variant_losses=0, iteration_batches=n, elided_method_frames=3 * n,
            iteration_early_exits=dict.fromkeys(retention.EARLY_EXITS | {"terminal_committed"}, 0),
            iteration_runs=[[run, n]], iteration_probes=probes,
            reissues=0,
            rows=[dict(first, objects=objects - 1, object_bytes=24, bytes=small, reissued=None),
                  dict(second, objects=1, object_bytes=size - small, bytes=size - small, reissued=None)],
            traffic=[dict(first, objects=objects - 1, bytes=small, retired_objects=0, retired_bytes=0),
                     dict(second, objects=heap_stats["published_allocs"] - (objects - 1),
                          bytes=heap_stats["published_bytes"] - small,
                          retired_objects=heap_stats["total_frees"],
                          retired_bytes=heap_stats["published_bytes"] - size)],
        )
    return row


def closed_samples():
    rows = [traced(0), traced(1)]
    # The two sites have the same caller and target. Only the header
    # distinguishes them. Counters include one constructor invocation.
    for row in rows:
        for phase, snap in row["heap_census"].items():
            snap["closed_flow_version"] = 1
            n = 1 if phase == "after_ctors" else row["invocation"] + 1
            for header, prefix, amounts in [
                (41, "", (3, 12, 340)), (41, "flow_", (2, 10, 280)), (49, "", (1, 4, 90))
            ]:
                for key, amount in zip(("owner", "turns", "steps"), amounts):
                    site = dict(caller=1, header=header, target=2, reason="iteration_closed_" + prefix + key)
                    snap["iteration_probes"].append([site, n * amount])
    return rows


class Producers(unittest.TestCase):
    def test_totals_exclude_constructors_and_previous_entries(self):
        rows = [traced(0), traced(1)]
        first, second = analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]
        self.assertEqual(first["producers"]["published_bytes"], 64_617_484 - 51_111)
        p = second["producers"]
        self.assertEqual((p["published_bytes"], p["published_objects"]), (64_565_727, 1_411_716))
        self.assertEqual(p["retired_bytes"], 64_565_727 - second["delta_bytes"])
        self.assertEqual(p["growth_bytes"] - p["release_bytes"], second["delta_bytes"])
        self.assertEqual(p["top_growth"][0]["origin"]["pc"], 0)
        self.assertIsNone(p["top_growth"][1]["origin"])
        self.assertEqual(p["top_growth"][0]["delta_objects"], 0)
        self.assertEqual(p["top_release"], [])

    def test_reissue_keeps_original_producer_and_changes_registered_type(self):
        stats = heap(128, 2, 256, 2, 128)
        stats.update(elided_allocs=2, elided_bytes=128, total_allocs=4, total_bytes=256, total_frees=2)
        snap = dict(rows=[], traffic=[], reissues=2)
        transfer = dict(function_id=4, pc=9, caller=0, return_pc=0)
        shapes = {(512, 24): 1, (512, 56): 1}
        for line, ty, size in [(1, 512, 48), (2, 0, 80)]:
            site = dict(file="vm.rs", line=line, origin=None, objects=1, bytes=size)
            snap["traffic"].append(dict(site, type_id=ty, retired_objects=0, retired_bytes=0))
            snap["rows"].append(dict(site, type_id=512, object_bytes=size, reissued=transfer))
        ledger = retention.producer_ledger(snap, stats, shapes)
        with self.assertRaisesRegex(ValueError, "uncharged"):
            retention.producer_interval(({}, 0), ledger, 0)
        p = retention.producer_interval(({}, 0), ledger, 2)
        self.assertEqual(p["reissues"], 2)
        self.assertEqual(p["top_published"][0]["published_type_id"], 0)
        snap["traffic"][1]["type_id"] = 2
        with self.assertRaisesRegex(ValueError, "producer type"):
            retention.producer_ledger(snap, stats, shapes)
        snap["traffic"][1]["type_id"] = 0
        snap["rows"][1]["line"] += 1
        with self.assertRaisesRegex(ValueError, "producer balance"):
            retention.producer_ledger(snap, stats, shapes)

    def test_shared_host_basename_merges_traffic_but_live_groups_are_unique(self):
        rows = [traced(0), traced(1)]
        snap = rows[1]["heap_census"]["after_entry"]
        for field in ("traffic", "rows"):
            group = snap[field][0]
            group["objects"] -= 1
            group["bytes"] -= 24
            snap[field].append(dict(group, objects=1, bytes=24))
            if field == "traffic":
                analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        with self.assertRaisesRegex(ValueError, "duplicate live group"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_reject_bad_attribution_at_unchanged_heap_totals(self):
        for mutate in [
            lambda c: c.pop("traffic"),
            lambda c: c["rows"][0].update(object_bytes=25),
            lambda c: c["rows"][1].update(reissued=False),
            lambda c: c["traffic"][1]["origin"].update(pc=False),
            lambda c: c["traffic"][1]["origin"].update(caller=0),
            lambda c: c["traffic"][1].update(line=2),
            lambda c: c["traffic"][1].update(bytes=c["traffic"][1]["bytes"] + 24,
                                             retired_bytes=c["traffic"][1]["retired_bytes"] + 24),
        ]:
            rows = [traced(0), traced(1)]
            mutate(rows[-1]["heap_census"]["after_entry"])
            with self.subTest(line=mutate.__code__.co_firstlineno), self.assertRaises(ValueError):
                analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        rows = [traced(0), traced(1)]
        rows[-1]["registered_shapes"]["after_entry"][1][0] += 1
        with self.assertRaisesRegex(ValueError, "registered shapes"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        rows = [traced(0), traced(1)]
        ctor = rows[-1]["heap_census"]["after_ctors"]
        for k in ("traffic", "rows"):
            ctor[k][0]["line"] += 1
        with self.assertRaisesRegex(ValueError, "constructor"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_equal_turnover_and_opposite_net_changes_stay_visible(self):
        old = {("vm.rs", i, (), 1): (2, 64, 1, 32) for i in range(1, 10)}
        new = {k: (3, 96, 2, 64) for k in reversed(old)}
        new["vm.rs", 1, (), 1] = (2, 64, 2, 64)
        new["vm.rs", 2, (), 1] = (3, 96, 1, 32)
        p = retention.producer_interval((old, 0), (new, 0), 0)
        self.assertEqual((p["growth_bytes"], p["release_bytes"]), (32, 32))
        self.assertEqual([s["line"] for s in p["top_published"]], [2, 3, 4, 5, 6])
        self.assertEqual(p["top_release"][0]["delta_objects"], -1)
        self.assertEqual(p["top_growth"][0]["delta_objects"], 1)
        with self.assertRaisesRegex(ValueError, "lost producer"):
            retention.producer_interval((new, 0), ({k: v for k, v in new.items() if k[1] != 1}, 0), 0)
        new["vm.rs", 3, (), 1] = (3, 87, 2, 55)
        new["vm.rs", 4, (), 1] = (3, 89, 2, 57)
        with self.assertRaisesRegex(ValueError, "producer publications"):
            retention.producer_interval((old, 0), (new, 0), 0)


class GraphCensus(unittest.TestCase):
    def test_closed_intervals_keep_flow_distinct_from_linear_and_nested_events(self):
        rows = closed_samples()
        last = rows[-1]["heap_census"]["after_entry"]
        # The second entry executes only linear projections at both sites.
        for probe in last["iteration_probes"]:
            if probe[0]["reason"].startswith("iteration_closed_flow_"):
                probe[1] = probe[1] * 2 // 3
        first, second = analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]
        for sample in (first, second):
            graph = sample["graph"]
            self.assertEqual(graph["graph_call"], 2)
            self.assertEqual(graph["closed"]["total"], dict(owner=4, turns=16, steps=430))
            self.assertEqual([s["header"] for s in graph["closed"]["sites"]], [41, 49])
        self.assertEqual(first["graph"]["closed"]["flow"], dict(owner=2, turns=10, steps=280))
        self.assertEqual(second["graph"]["closed"]["flow"], dict(owner=0, turns=0, steps=0))

    def test_missing_instrumentation_does_not_report_zero_flow(self):
        rows = closed_samples()
        for row in rows:
            for snap in row["heap_census"].values():
                del snap["closed_flow_version"]
                snap["iteration_probes"] = [p for p in snap["iteration_probes"]
                                            if not p[0]["reason"].startswith("iteration_closed_flow_")]
        for sample in analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]:
            closed = sample["graph"]["closed"]
            self.assertEqual(closed["total"]["steps"], 430)
            self.assertIsNone(closed["flow"])
            self.assertIsNone(closed["sites"][0]["flow"])

    def test_closed_flow_version_is_fixed_even_if_nothing_committed(self):
        rows = [traced(0), traced(1)]
        for row in rows:
            for snap in row["heap_census"].values():
                snap["closed_flow_version"] = 1
        for sample in analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]:
            closed = sample["graph"]["closed"]
            self.assertEqual(closed["flow"], dict(owner=0, turns=0, steps=0))
            self.assertEqual(closed["sites"], [])
        del rows[-1]["heap_census"]["after_entry"]["closed_flow_version"]
        with self.assertRaisesRegex(ValueError, "closed flow version changed"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_closed_schedule_is_bounded_for_each_class(self):
        key = (1, 42, "iteration_closed_turns", 2)
        probes = {key: 64, (1, 42, "iteration_closed_owner", 2): 1,
                  (1, 42, "iteration_closed_steps", 2): 920}
        counts = retention.closed_interval({}, probes, 920, 1)
        self.assertEqual(counts["total"]["turns"], 64)
        for turns in (0, 65):
            with self.assertRaisesRegex(ValueError, "inconsistent closed"):
                retention.closed_interval({}, {**probes, key: turns}, 920, 1)

    def test_closed_scope_must_balance_per_site_per_entry(self):
        for fault in ("bool", "unknown", "absent", "moved", "owner", "turns", "steps",
                      "partial", "overspent", "spelling"):
            rows = closed_samples()
            snap = rows[-1]["heap_census"]["after_entry"]
            if fault in ("bool", "unknown"):
                snap["closed_flow_version"] = True if fault == "bool" else 2
            if fault == "absent":
                del snap["closed_flow_version"]
            for probe in snap["iteration_probes"]:
                site, count = probe
                reason = site["reason"]
                if reason.startswith("iteration_closed_flow_"):
                    if fault == "moved":
                        site["target"] = 3
                    if reason == "iteration_closed_flow_" + fault:
                        # Still below the overall total, above the interval total.
                        probe[1] = {"owner": 8, "turns": 33, "steps": 901}[fault]
                    if fault == "partial" and reason == "iteration_closed_flow_steps":
                        probe[1] = 560
                    if fault == "spelling":
                        site["reason"] += "_"
                if fault == "overspent" and reason == "iteration_closed_steps":
                    probe[1] = STEPS
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_closed_and_batch_steps_share_one_budget(self):
        rows = closed_samples()
        snap = rows[-1]["heap_census"]["after_entry"]
        steps = next(p for p in snap["iteration_probes"]
                     if p[0]["header"] == 41 and p[0]["reason"] == "iteration_closed_steps")
        steps[1] = 680 + STEPS - 90 - 71  # prior total, second site and one ordinary batch
        analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        steps[1] += 1
        with self.assertRaisesRegex(ValueError, "closed and batch charges"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_observer_backedge_counts_one_jump_without_an_extra_call_or_batch(self):
        rows = [traced(0), traced(1)]
        for row in rows:
            for snap in row["heap_census"].values():
                probes = snap["iteration_probes"]
                probes.append([dict(caller=1, header=40, target=2,
                                    reason="graph_observer_backedge"), probes[0][1] // 2])
        for sample in analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]:
            g = sample["graph"]
            self.assertEqual((g["graph_observer_backedge"], g["graph_call"], g["full_turns"]),
                             (1, 2, 2))
            self.assertIn(dict(caller=1, pc=40, target=2, event="graph_observer_backedge",
                               count=1), g["sites"])

    def test_private_method_is_a_subset_at_its_exact_site_and_interval(self):
        rows = [traced(0), traced(1)]
        for row in rows:
            for snap in row["heap_census"].values():
                probes = snap["iteration_probes"]
                for reason, count in (("graph_method", 2 * probes[0][1]),
                                      ("graph_private_method", probes[0][1])):
                    probes.append([dict(caller=1, header=73, target=9, reason=reason), count])
        for sample in analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]:
            g = sample["graph"]
            self.assertEqual((g["graph_method"], g["graph_private_method"]), (4, 2))
            self.assertEqual(sum(x["count"] for x in g["sites"] if x["event"] == "graph_method"), 4)
            self.assertFalse(any(x["event"] == "graph_private_method" for x in g["sites"]))
            methods = [x for x in g["sites"] if x["event"] == "graph_method"]
            self.assertEqual([x["private_count"] for x in methods], [2])
        private = rows[-1]["heap_census"]["after_entry"]["iteration_probes"][-1]
        for field in ("caller", "header", "target"):
            private[0][field] += 1
            with self.assertRaises(ValueError):
                analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
            private[0][field] -= 1
        # Cumulative counts are still consistent. Only the interval overflows.
        private[1] += 3
        with self.assertRaisesRegex(ValueError, "interval"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)


    def test_method_returns_are_distinct_from_calls_and_complete_turns(self):
        rows = [traced(0), traced(1)]
        for row in rows:
            for snapshot in row["heap_census"].values():
                probes = snapshot["iteration_probes"]
                probes.append([dict(caller=1, header=73, target=9, reason="graph_method"),
                               2 * probes[0][1]])
        samples = analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]
        for sample in samples:
            graph = sample["graph"]
            self.assertEqual((graph["graph_method"], graph["graph_call"], graph["full_turns"]),
                             (4, 2, 2))
            self.assertIn(dict(caller=1, pc=73, target=9, event="graph_method", count=4),
                          graph["sites"])
        rows[-1]["heap_census"]["after_entry"]["iteration_probes"][-1][0]["target"] = 2
        with self.assertRaises(ValueError):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_counts_are_per_invocation_and_skip_ctor_publications(self):
        rows = [traced(0), traced(1)]
        samples = analyze(rows, OUTPUT * 2, entries=2, graph_census=True)["samples"]
        for sample in samples:
            graph = sample["graph"]
            self.assertEqual((graph["batches"], graph["projected_turns"], graph["full_turns"]), (1, 3, 2))
            self.assertEqual((graph["graph_call"], graph["graph_indexed_load"], graph["graph_store_block"]),
                             (2, 3, 1))
            self.assertEqual([site["pc"] for site in graph["sites"]], [12, 45, 49])
        with self.assertRaises(ValueError):
            analyze(rows, OUTPUT * 2, entries=2)  # keep release measurements closed
        with self.assertRaises(ValueError):
            analyze([measurement(0), measurement(1)], OUTPUT * 2, entries=2, graph_census=True)

    def test_reject_incomplete_contradictory_or_regressing_snapshots(self):
        for mutate in [
            lambda c: c.update(iteration_losses=1),
            lambda c: c.update(complete=False),
            lambda c: c.update(elided_method_frames=10),
            lambda c: c.update(tracked_bytes=0),
            lambda c: c["iteration_early_exits"].update(producer_branch=1),
            lambda c: c["iteration_early_exits"].update(terminal_committed=1),
            lambda c: c["iteration_runs"][0][0].update(saved_writes=0),
            lambda c: c["iteration_runs"][0][0].update(charged_steps=0),
            lambda c: c["iteration_runs"][0][0].update(requested_turns=65),
            lambda c: c["iteration_probes"][0][0].update(reason="graph_calI"),
            lambda c: c["iteration_probes"][-1].__setitem__(1, 2),
            lambda c: c.update(iteration_probes=None),
            lambda c: c["iteration_runs"][0][0].update(projected_turns=0),
            lambda c: c["iteration_runs"][0][0].update(full_turns=1),
            lambda c: c["iteration_probes"][1][0].update(target=10),
            lambda c: c["iteration_probes"][0].__setitem__(1, True),
            lambda c: c["iteration_probes"][0].__setitem__(1, 1),
            lambda c: c["iteration_probes"].append(c["iteration_probes"][0]),
        ]:
            rows = [traced(0), traced(1)]
            mutate(rows[-1]["heap_census"]["after_entry"])
            with self.subTest(line=mutate.__code__.co_firstlineno), self.assertRaises(ValueError):
                analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_terminal_is_a_subset_in_each_interval(self):
        rows = [traced(0), traced(1)]
        for index, row in enumerate(rows, 2):
            c = row["heap_census"]["after_entry"]
            c["iteration_runs"][0][0].update(full_turns=3, exit_pc=40)
            # Keep one partial ctor run and add some complete turns.
            c["iteration_runs"][0][1] -= 1
            c["iteration_runs"].extend(row["heap_census"]["after_ctors"]["iteration_runs"])
            c["iteration_early_exits"].update(producer_branch=1, store_guard=index - 2)
        analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        c["iteration_runs"][0][0]["charged_steps"] = 73
        with self.assertRaisesRegex(ValueError, "backedge cost"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        c["iteration_runs"][0][0]["charged_steps"] = 71
        c["iteration_early_exits"]["terminal_committed"] = 1
        c["elided_method_frames"] += 1
        with self.assertRaisesRegex(ValueError, "terminal interval"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_ctor_counts_do_not_hide_foreign_local_sites(self):
        rows = [traced(0), traced(1)]
        for row in rows:
            row["heap_census"]["after_ctors"]["iteration_probes"][1][0]["target"] = 9
        with self.assertRaisesRegex(ValueError, "foreign local"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)

    def test_check_shapes_and_cbgr_against_the_same_invocation(self):
        rows = [traced(0), traced(1)]
        rows[-1]["registered_shapes"]["after_entry"][0][2] -= 1
        with self.assertRaisesRegex(ValueError, "shape totals"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)
        rows[-1] = traced(1)
        rows[-1]["cbgr_user_census"]["after_entry"]["dropped"] = 1
        with self.assertRaisesRegex(ValueError, "dropped"):
            analyze(rows, OUTPUT * 2, entries=2, graph_census=True)


class ChangingInputs(unittest.TestCase):
    references = [(0, STEPS, OUTPUT), (1, STEPS + 3, b"second\x00"), (0, STEPS, OUTPUT)]

    def test_cli_requires_an_ordered_reference_for_every_entry(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "log").write_bytes(encoded(self.sequence()))
            (root / "out").write_bytes(b"".join(data for _, _, data in self.references))
            args = ["--stderr", str(root / "log"), "--stdout", str(root / "out"),
                    "--payload-blake3", PAYLOAD, "--entry", "@script", "--entries", "3"]
            refs = []
            for slot, steps, data in self.references:
                answer = root / str(slot)
                answer.write_bytes(data)
                refs += ["--fixture", str(slot), str(steps), str(answer)]
            for schedule, code in ((refs, 0), (refs[:-4], 2), (refs[4:] + refs[:4], 2),
                                    (refs[:-3] + ["2"] + refs[-2:], 2)):
                out = io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(retention.main(args + schedule), code)
                if code == 0:
                    self.assertEqual([s["fixture_slot"] for s in json.loads(out.getvalue())["samples"]],
                                     [0, 1, 0])
                else:
                    self.assertEqual(out.getvalue(), "")

    def sequence(self):
        rows = [measurement(i) for i in range(3)]
        limit = rows[0]["max_instructions"]
        for sample, (slot, steps, _) in zip(rows, self.references):
            sample.update(entries=3, fixture_slot=slot, entry_instructions=steps, cumulative_limit=limit)
            limit += steps
        return rows

    def replay(self, rows, references=None, data=None):
        if data is None:
            data = b"".join(ref[2] for ref in self.references)
        return retention.analyze(io.BytesIO(encoded(rows)), io.BytesIO(data),
                                 self.references if references is None else references,
                                 payload_blake3=PAYLOAD, entry="@script", entries=3,
                                 max_growth_bytes=0, max_growth_objects=0)

    def test_ordered_fixture_replay_preserves_accounting_and_budgets(self):
        result = self.replay(self.sequence())
        self.assertIsNone(result["entry_instructions"])
        self.assertIsNone(result["expected_stdout_sha256"])
        self.assertEqual([row["entry_instructions"] for row in result["samples"]],
                         [STEPS, STEPS + 3, STEPS])
        self.assertEqual([row["fixture_slot"] for row in result["samples"]], [0, 1, 0])
        self.assertEqual(result["status"], "over_budget")

    def test_reject_changed_schedule_fuel_and_results(self):
        for field, value in (("fixture_slot", 1), ("fixture_slot", False),
                             ("cumulative_limit", 1_000_000_000 + 2 * STEPS),
                             ("entry_instructions", STEPS + 3), ("entry_index", 5)):
            rows = self.sequence()
            rows[-1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.replay(rows)
        for refs in [self.references[:2], self.references[:2] + [(0, STEPS + 1, OUTPUT)],
                     self.references[:2] + [(0, STEPS, b"wrong")]]:
            with self.assertRaises(ValueError):
                self.replay(self.sequence(), refs)
        for data in [OUTPUT * 3, OUTPUT + b"second\x00", OUTPUT + b"second\x00" + OUTPUT + b"x"]:
            with self.assertRaises(ValueError):
                self.replay(self.sequence(), data=data)
        with self.assertRaises(ValueError):
            self.replay(self.sequence(), references=OUTPUT)


class Retention(unittest.TestCase):
    def test_thread_tables_can_exceed_budget_independently_of_heap(self):
        for row in self.rows[1:]:
            row["thread_value_tables"]["after_entry"] = tables(194, 4096)
        for entries, capacity, exceeded in ((1, 2048, []), (0, 2048, ["table_entries"]),
                                             (1, 0, ["table_capacity_bytes"])):
            result = analyze(self.rows, max_growth_table_entries=entries,
                             max_growth_table_capacity_bytes=capacity)
            self.assertEqual(result["exceeded"], exceeded)
            self.assertEqual(result["max_growth"]["table_capacity_bytes"], 2048)
        with self.assertRaises(ValueError):
            analyze(self.rows, max_growth_table_entries=-1)

    def setUp(self):
        self.rows = [measurement(i) for i in range(12)]

    def test_growth_from_first_entry_and_inclusive_limits(self):
        report = analyze(self.rows, max_growth_bytes=14_871_241, max_growth_objects=12_892)
        self.assertEqual(report["growth"], {"bytes": 14_871_241, "objects": 12_892})
        self.assertEqual(report["max_growth"], report["growth"])
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["samples"][0]["delta_bytes"], 1_352_617)
        self.assertEqual(report["samples"][1]["delta_objects"], 1172)
        self.assertEqual(report["samples"][-1]["table_entries"], 193)
        self.assertEqual(analyze(self.rows, max_growth_objects=12_891)["exceeded"], ["objects"])

    def test_growth_budget_applies_to_each_boundary(self):
        spike = self.rows[10]["vm_heap"]["after_entry"]
        spike["allocated"] += 1_500_000
        spike["peak_bytes"] = spike["allocated"]
        spike["object_count"] += 2000
        spike["total_frees"] -= 2000
        report = analyze(self.rows, max_growth_bytes=14_871_241, max_growth_objects=12_892)
        self.assertEqual(report["status"], "over_budget")
        self.assertEqual(report["exceeded"], ["bytes", "objects"])
        self.assertEqual(report["max_growth"], {"bytes": 15_019_310, "objects": 13_720})
        self.assertLess(report["samples"][-1]["delta_bytes"], 0)

    def test_two_entries_with_elided_pairs(self):
        rows = self.rows[:2]
        for i, row in enumerate(rows):
            row["entries"] = 2
            after = row["vm_heap"]["after_entry"]
            for unit, delta in (("allocs", i + 1), ("bytes", 32 * (i + 1))):
                after["elided_" + unit] = delta
                after["published_" + unit] -= delta
        self.assertEqual(analyze(rows, OUTPUT * 2, entries=2)["growth"]["bytes"], 1_351_931)
        after["elided_allocs"] = 0
        after["published_allocs"] = after["total_allocs"]
        with self.assertRaisesRegex(ValueError, "elided_allocs decreased"):
            analyze(rows, OUTPUT * 2, entries=2)

    def test_retired_collection_counter_is_rejected_even_when_zero(self):
        for phase in ("after_ctors", "after_entry"):
            for value in (0, 1):
                with self.subTest(phase=phase, value=value):
                    self.rows[0] = measurement(0)
                    self.rows[0]["vm_heap"][phase]["collections"] = value
                    with self.assertRaisesRegex(ValueError, "unexpected fields in vm_heap snapshot"):
                        analyze(self.rows)

    def test_identity_steps_and_counter_mutations(self):
        for key, value in (
            ("payload_blake3", "a" * 64), ("entry", "other.main"), ("entry_index", 6),
            ("retained_image_facts", 1), ("entries", 13), ("invocation", 7), ("vbc_len", 4),
            ("decoded_len", 67_108_865), ("ctor_instructions", 0), ("entry_instructions", STEPS + 1),
            ("max_instructions", 0), ("cumulative_limit", 1_000_000_000),
            ("timeout_ms_per_invocation", 301_000), ("load_cpu_ns", 11), ("unknown", 1),
            ("vm_heap.after_ctors.allocated", 50_640), ("vm_heap.after_ctors.cbgr_validations", False),
            ("vm_heap.after_ctors.cbgr_failures", 1), ("vm_heap.after_entry.generation_mismatches", 1),
            ("vm_heap.after_entry.epoch_violations", 1), ("vm_heap.after_entry.cbgr_failures", 1),
            ("vm_heap.after_entry.cbgr_validations", 0.0), ("vm_heap.after_entry.cbgr_validations", 1 << 64),
            ("vm_heap.after_entry.total_allocs", -1), ("vm_heap.after_entry.total_bytes", 1),
            ("vm_heap.after_entry.allocated", 8), ("vm_heap.after_entry.total_frees", 3),
            ("vm_heap.after_entry.peak_bytes", 1 << 60), ("vm_heap.after_entry.peak_bytes", 0),
            ("thread_value_tables.after_entry.thin_refs.entries", 1),
            ("thread_value_tables.after_entry.boxed_i64.entries", 192),
            ("thread_value_tables.after_ctors.boxed_i64.entries", True),
        ):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                row = self.rows[5] = measurement(5)
                *path, field = key.split(".")
                for part in path:
                    row = row[part]
                row[field] = value
                analyze(self.rows)

    def test_inconsistent_transitions_even_with_balanced_snapshots(self):
        before, now = [row["vm_heap"]["after_entry"] for row in self.rows[:2]]
        now["total_frees"] = before["total_frees"]
        now["total_allocs"] = now["published_allocs"] = now["total_frees"] + now["object_count"]
        with self.assertRaisesRegex(ValueError, "freed"):
            analyze(self.rows)
        self.rows[1] = measurement(1)
        before["cbgr_validations"] = 1
        with self.assertRaisesRegex(ValueError, "cbgr_validations decreased"):
            analyze(self.rows)

    def test_consistent_but_untrusted_runs(self):
        for key, value in (("payload_blake3", "0" * 64), ("entry", "unrelated.main"),
                           ("entry_instructions", 0), ("ctor_instructions", 1_000_000_000 - STEPS + 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                analyze([dict(row, **{key: value}) for row in self.rows])

    def test_peak_cannot_decrease_even_when_above_live_bytes(self):
        self.rows[0]["vm_heap"]["after_entry"]["peak_bytes"] = 4_000_000
        with self.assertRaisesRegex(ValueError, "peak_bytes decreased"):
            analyze(self.rows)

    def test_malformed_incomplete_or_mixed_runs(self):
        data = encoded(self.rows)
        for raw in (data[:-1], data + b"\n", data + data, b"[]\n", b"warning\n" + data,
                    b'{"invocation": 1,' + data[1:], encoded(self.rows[1:]),
                    encoded(self.rows[:-1]), encoded(self.rows[::-1])):
            with self.subTest(prefix=raw[:30]), self.assertRaises(ValueError):
                analyze(raw)
        for stdout in (OUTPUT * 11, OUTPUT * 12 + b"\n", OUTPUT * 4 + b"x" + OUTPUT * 8):
            with self.assertRaisesRegex(ValueError, "stdout"):
                analyze(self.rows, stdout)

    def test_cli_exit_codes(self):
        with tempfile.TemporaryDirectory() as temp:
            args = ["--payload-blake3", PAYLOAD, "--entry", "@script"]
            for name, data in (("stderr", encoded(self.rows)), ("stdout", OUTPUT * 12),
                               ("expected", OUTPUT)):
                path = Path(temp) / name
                path.write_bytes(data)
                args += ["--" + name, str(path)]
            for extra, code in (([], 0), (["--max-growth-bytes", "0"], 1),
                                (["--max-growth-objects", "-1"], 2), (["--entries", "257"], 2)):
                out = io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(retention.main(args + extra), code)
                if code == 2:
                    self.assertEqual(out.getvalue(), "")
                else:
                    self.assertEqual(json.loads(out.getvalue())["status"], "over_budget" if code else "ok")


if __name__ == "__main__":
    unittest.main()
