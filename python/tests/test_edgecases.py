from vopt.edgecases import edge_case_gap


def test_gap_reported_when_class_missing():
    c = {"input": "buf = [], n = 0", "expected": "0", "got": "1", "failedProperty": "equal"}
    assert edge_case_gap(c, ["large values"]).startswith("The model did not list")


def test_no_gap_when_any_class_listed():
    c = {"input": "buf = [], n = 0", "expected": "0", "got": "1", "failedProperty": "equal"}
    assert edge_case_gap(c, ["empty slice"]) is None
