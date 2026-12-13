#!/usr/bin/env python3
"""A semantic negative control on a temporary copy of each finality image."""

import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ISA = ROOT / "BtcLean/Impl/ISA"

# Each replacement takes the equality case. One input has lock time and
# height 1, with a sequence of 0. The normal helper rejects this input.
CASES = [
    ("btcdRV64", "btcd-riscv64", "RV64", "btcdRiscV", 92, "63497300", "63d96300"),
    ("btcdAMD64", "btcd-amd64", "X86", "btcdX86", 77, "7f0c", "7d0c"),
    ("coreRV64", "core28/riscv64/bitcoind", "RV64", "coreRiscV", 52, "63c0c802", "63501603"),
    ("coreAMD64", "core28/x86_64/bitcoind", "X86", "coreX86", 52, "7c23", "7e23"),
]


def rows(table, name):
    with (HERE / table).open() as f:
        return [r for r in csv.DictReader(f, delimiter="\t") if r["target"] == name]


def change(cache, work, name, path, offset, old, new):
    old, new = bytes.fromhex(old), bytes.fromhex(new)
    symbol = rows("symbols.tsv", name)[0]
    pc, n = int(symbol["address"], 0), int(symbol["bytes"])
    segment, = [
        s for s in rows("segments.tsv", name)
        if "PF_X" in s["flags"] and 0 <= pc - int(s["address"], 0) <= int(s["file_bytes"]) - n
    ]
    start = int(segment["file_offset"], 0) + pc - int(segment["address"], 0)
    raw = (cache / path).read_bytes()
    original = raw[start:start+n]
    if sha256(original).hexdigest() != symbol["sha256"]:
        raise ValueError(f"{name} symbol changed")
    if original[offset:offset+len(old)] != old or len(new) != len(old) or old == new:
        raise ValueError(f"{name} wrong original or replacement")
    pos = start + offset
    copy = work / name
    copy.write_bytes(raw[:pos] + new + raw[pos+len(old):])
    altered = copy.read_bytes()
    if altered[:pos] != raw[:pos] or altered[pos+len(old):] != raw[pos+len(old):]:
        raise ValueError(f"{name} changed outside the requested branch")
    print(f"{name} +{offset} {old.hex()} -> {new.hex()}, ELF {sha256(altered).hexdigest()}")
    return original, altered[start:start+n]


def lean(work, name, source):
    file = work / (name + ".lean")
    file.write_text(source)
    return subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def binding(name, image):
    values = ", ".join(f"0x{byte:02x}" for byte in image)
    return f"private def {name} : Array (BitVec 8) := #[{values}]\n"


def proof(work, arch, name, image, changed):
    core = name.startswith("core")
    source = (ISA / arch / ("CoreFinality.lean" if core else "Finality.lean")).read_text()
    # Give the image its original local name. Keep every proof term unchanged.
    insert = "variable {base : Word}"
    if source.count(insert) != 1:
        raise ValueError("missing or ambiguous binding position")
    source = source.replace(insert, binding(name, image) + "\n" + insert)
    result = lean(work, arch + "Check", source)
    if not changed:
        if result.returncode:
            raise RuntimeError(result.stdout)
        return
    # A syntax error, wrong digest, undecodable operation, or inconsistent
    # release layout is insufficient. The strict comparison must stop reducing.
    marker = "· simp only [passed, decide_true, ite_true]\n"
    if source.count(marker) != 1:
        raise ValueError("missing or ambiguous strict cutoff")
    expected = source[:source.index(marker) + len(marker)].count("\n") + 1
    error = re.search(r"(?m)^.+\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.+)", result.stdout)
    if result.returncode != 1 or not error or int(error[1]) != expected:
        raise RuntimeError(f"{name} unexpected proof result\n{result.stdout}")
    if core:
        # The Core proofs join at the shared epilogue. The altered PC
        # must still depend on the non-strict comparison at that join.
        first = result.stdout[error.start():].split("\n" + str(work), 1)[0]
        regs = (17, 12) if arch == "RV64" else (8, 2)
        test = f"if decide (BitVec.toInt (r {regs[0]}) ≤ BitVec.toInt (r {regs[1]}))"
        if "pc := " + test not in " ".join(first.split()):
            raise RuntimeError(f"{name} unexpected comparison failure\n{first}")
    elif "expected an offset from base, got if decide" not in error[2] or "≤" not in error[2]:
        raise RuntimeError(f"{name} unexpected proof result\n{result.stdout}")
    print(f"{name} strict cutoff proof rejected at line {expected}")


def main(cache):
    subprocess.run(["go", "-C", str(HERE), "run", ".", str(cache)], check=True)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name, path, arch, run, offset, old, new in CASES:
            original, altered = change(cache, work, name, path, offset, old, new)
            test = (HERE / "FinalityControl.lean").read_text()
            test += "\n" + binding("beforeBytes", original) + binding("afterBytes", altered)
            test += f"#eval FinalityControl.{run} beforeBytes\n"
            test += f"#eval FinalityControl.{run} afterBytes\n"
            result = lean(work, "Witness", test)
            if result.returncode or result.stdout.splitlines() != ["some 0#64", "some 1#64"]:
                raise RuntimeError(f"{name} expected two returns, 0 then 1\n{result.stdout}")
            print(f"{name} returned 0 before, 1 after")
            proof(work, arch, name, original, False)
            proof(work, arch, name, altered, True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
