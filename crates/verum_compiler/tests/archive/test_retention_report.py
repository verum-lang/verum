"""Exercise the report without a stdlib build: python3 -B test_retention_report.py."""
import unittest

from retention_report import report


def complete(records):
    return records + [["end", len(records), sum(row[0] == "kept" for row in records)]]


def wave(reverse=False):
    # Equal ids, different owners. A method is present in the protocol table
    # and by name. Its self-supporting cycle cannot keep it live on its own.
    a, b, method = ({"F": key} for key in ([0, 5], [1, 5], [0, 7]))
    surface = {"Surface": [0, 1]}
    records = [
        ["keep/1", 21, 4, 1, False, 2, "primary"],
        ["entry", 0, "A", 2, 2],
        ["entry", 1, "B", 1, 0],
        ["edge", "Root", a, "registered", None],
        ["admit", 0, 5],
        ["edge", a, b, "direct.external", [5, "B.work", "Closure"]],
        ["admit", 1, 5],
        ["edge", a, surface, "construct.surface", None],
    ]
    reasons = ["surface.name", "surface.protocol"]
    if reverse:
        reasons.reverse()
    return records + [
        ["edge", surface, method, reasons[0], None],
        ["admit", 0, 7],
        ["edge", surface, method, reasons[1], None],
        ["edge", method, surface, "construct.surface", None],
        ["kept", 0, 5, "work", 2, None],
        ["kept", 1, 5, "work", 3, None],
        ["kept", 0, 7, "A.finish", 4, 1],
    ]


class RetentionReport(unittest.TestCase):
    def test_only_exclusive_construction_of_the_declaring_type_counts(self):
        # The protocol edge is removed from the fixture, as is the self-edge.
        records = [row for row in wave() if row[0] != "edge" or (
            row[3] != "surface.protocol" and row[1] != {"F": [0, 7]})]

        def leaves(extra=()):
            result = report(complete(records + list(extra)), construction=True)
            return result["construction_leaves"]

        self.assertEqual(leaves(), [(0, 7, "A.finish", 4, 1)])
        surface, method = {"Surface": [0, 1]}, {"F": [0, 7]}
        for source, target, reason in [
            ("Root", method, "registered"),
            ("Root", surface, "wanted.surface"),
            ({"F": [1, 5]}, surface, "receiver.surface"),
            (surface, method, "surface.protocol"),
            (surface, method, "surface.blanket"),
            (method, method, "direct.local"),
            ({"F": [0, 5]}, method, "future.reason"),
        ]:
            with self.subTest(reason=reason):
                detail = [7, "Call"] if reason.startswith("direct.") else None
                self.assertEqual(leaves([["edge", source, target, reason, detail]]), [])
        records[-1][-1] = 2
        self.assertEqual(leaves(), [])
        records[-1][-1] = 1
        records[-2][3] = "A.finish"
        self.assertEqual(leaves(), [])
        records[0][-1] = "supplemental"
        self.assertRaises(ValueError, leaves)

    def test_first_visitor_can_change_without_changing_canonical_paths(self):
        a, b = (report(complete(wave(reverse)), {"A.finish"}) for reverse in (False, True))
        self.assertNotEqual(a["actual_admission"], b["actual_admission"])
        self.assertEqual(a["topology_sha256"], b["topology_sha256"])
        self.assertEqual(a["watch"][0]["canonical_path"], b["watch"][0]["canonical_path"])
        self.assertEqual(a["calls"]["Closure"], 1)
        self.assertEqual(a["census"]["source_bc_bytes"], 9)
        self.assertEqual(a["watched_name_edges_ignored"]["rows"], 0)
        both = a["unreachable_if_edges_ignored"]["surface.name+surface.protocol+surface.blanket"]
        self.assertEqual((both["rows"], both["source_bc_bytes"]), (1, 4))
        self.assertEqual(a["repeated_surface_requests"], 1)

    def test_missing_owners_admissions_causes_or_footer_are_rejected(self):
        records = wave()
        for index in (2, 6, 7, -1):
            with self.subTest(index=index):
                damaged = records.copy()
                damaged.pop(index)
                self.assertRaises(ValueError, report, complete(damaged))
        self.assertRaises(ValueError, report, records)
        self.assertRaises(ValueError, report, complete(records) + [["end", 0, 0]])
        self.assertRaises(ValueError, report, records + [["end", 123, 3]])


if __name__ == "__main__":
    unittest.main()
