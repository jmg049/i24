"""Checks that the type stub matches the built extension module.

``mypy.stubtest`` imports the installed package and compares every class, method,
signature and attribute with ``i24/__init__.pyi``. Names it flags that are left out
of the stub on purpose are listed, with reasons, in ``stubtest_allowlist.txt``.
"""

import subprocess
import sys
from pathlib import Path

import pytest

import i24

ALLOWLIST = Path(__file__).with_name("stubtest_allowlist.txt")


def test_all_lists_the_public_names():
    assert sorted(i24.__all__) == ["I24", "U24"]
    for name in i24.__all__:
        assert hasattr(i24, name)


def test_stub_matches_runtime(tmp_path):
    pytest.importorskip("mypy")
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "mypy.stubtest",
            "i24",
            "--allowlist",
            str(ALLOWLIST),
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
    )
    assert result.returncode == 0, result.stdout + result.stderr
