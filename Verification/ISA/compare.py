#!/usr/bin/env python3
"""Compare candidate front ends on the authenticated finality symbols.

Run prepare.sh first. This probe is diagnostic only. No generated assembly,
instruction boundary or Sail result is used as an input to a proof.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
MACH = """import LeanRV64D

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

def config : (r : Register) → Option (RegisterType r)
  | .misa => some 0x800000000014112D#64
  | .cur_privilege => some Privilege.User
  | .menvcfg => some 0xA000000000000000#64
  | .senvcfg => some 0#64
  | _ => none

noncomputable def accept : SailM instruction → Bool
  | .pure (.ILLEGAL _) | .pure (.C_ILLEGAL _) => false
  | .pure _ => true
  | .impure (.ok (.regRead r)) k =>
    match config r with
    | some x => accept (k x)
    | none => false
  | _ => false
"""

SHIP = """import LeanRV64DExecutable

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64DExecutable LeanRV64DExecutable.Functions

def initial : SequentialState RegisterType trivialChoiceSource :=
  let r : Std.ExtDHashMap Register RegisterType := ∅
  let r := r.insert .misa 0x800000000014112D#64
  let r := r.insert .cur_privilege Privilege.User
  let r := r.insert .menvcfg 0xA000000000000000#64
  let r := r.insert .senvcfg 0#64
  ⟨r, (), default, default, default, default⟩

def accept (m : SailM instruction) : Bool :=
  match m.run initial with
  | .ok (.ILLEGAL _) _ | .ok (.C_ILLEGAL _) _ => false
  | .ok _ _ => true
  | .error _ _ => false
"""

def lean(project, toolchain, source):
    with tempfile.TemporaryDirectory() as tmp:
        name = Path(tmp) / "Probe.lean"
        name.write_text(source)
        start = time.monotonic()
        result = subprocess.run(
            ["lake", "+leanprover/lean4:" + toolchain, "env", "lean", str(name)],
            cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(project.name, f"{time.monotonic()-start:.2f}s")
        return result


def rv64(candidates):
    images = (ROOT / "BtcLean/Impl/ISA/FinalityImages.lean").read_text()
    checks = "set_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n"
    evals = ""
    for target, size in [("btcdRV64", 162), ("coreRV64", 114)]:
        tests = []
        data = images.split(f"def {target} :")[1].split("#[")[1].split("]")[0]
        code = bytes(int(b, 16) for b in data.split(","))
        off = 0
        while off < len(code):
            wide = code[off] & 3 == 3
            n = 4 if wide else 2
            if off + n > len(code):
                raise ValueError(f"{target} has a partial instruction at byte {off}")
            word = int.from_bytes(code[off:off+n], "little")
            decode = "ext_decode" if wide else "ext_decode_compressed"
            checks += f"example : accept ({decode} {word}) = true := by decide +kernel\n"
            tests.append(f"accept ({decode} {word})")
            off += n
        if off != size:
            raise ValueError(f"{target} contains {off} bytes, expected {size}")
        print(target, off, "bytes", len(tests), "instructions")
        evals += "#eval [" + ",\n".join(tests) + "].count true\n"
    for path, version, header in [
        ("mach/model/Lean_RV64D", "v4.32.2", MACH),
        ("ship/riscv-lean/Lean_RV64D_executable", "v4.34.1", SHIP),
    ]:
        result = lean(candidates / path, version, header + (checks if header == MACH else evals))
        print(result.stdout[:1500] or f"{checks.count('example')} kernel checks")
        result.check_returncode()
        if header == SHIP and result.stdout.split() != ["50", "41"]:
            raise RuntimeError("unexpected Sail decode counts")


def amd64(candidates, cache):
    sys.path.insert(0, str(candidates / "x86lean/scripts"))
    import asm_front

    lines = ["import Kraken.X64.Parser"]
    offsets = {}
    for target, path, pc, size in [
        ("btcd", "btcd-amd64", 0x7c1640, 130),
        ("core", "core28/x86_64/bitcoind", 0x46d9d0, 124),
    ]:
        out = subprocess.check_output([
            os.environ.get("OBJDUMP", "llvm-objdump"), "-d",
            "--start-address=" + hex(pc), "--stop-address=" + hex(pc+size), cache / path,
        ], text=True)
        entries = [x for _, block in asm_front.parse_listing(out) for x in block]
        end = pc
        failures = 0
        start = time.monotonic()
        for a, n, s in entries:
            if a != end or n <= 0:
                raise ValueError(f"{target} listing discontinuity at {end:#x}")
            end = a + n
            try:
                asm_front.translate(a, n, s)
            except asm_front.Refused:
                failures += 1
                print("x86lean rejected", target, a-pc, s)
            s = re.sub(r'0x([0-9a-f]+) <[^>]*>', lambda m: 'L'+m[1], s)
            lines.append(f"#check ⸨dir| {s.expandtabs()} ⸩")
            offsets[len(lines)] = (target, a-pc, s)
        if end != pc + size:
            raise ValueError(f"{target} ends at {end:#x}, expected {pc+size:#x}")
        print("x86lean", target, f"{len(entries)-failures}/{len(entries)}",
              f"{time.monotonic()-start:.4f}s")
    result = lean(candidates / "kraken", "nightly-2026-09-21", "\n".join(lines))
    errors = set()
    for line in result.stdout.splitlines():
        if "error" not in line:
            continue
        match = re.search(r"Probe\.lean:(\d+):\d+: error", line)
        if not match or int(match[1]) not in offsets:
            raise RuntimeError(line)
        errors.add(int(match[1]))
    if result.returncode and not errors:
        raise RuntimeError(result.stdout)
    for i in sorted(errors):
        print("Kraken rejected", *offsets[i])
    for target in ("btcd", "core"):
        rows = {i for i, item in offsets.items() if item[0] == target}
        print("Kraken", target, f"{len(rows-errors)}/{len(rows)}")


if __name__ == "__main__":
    cache = Path(sys.argv[1]).resolve()
    candidates = cache / "candidates"
    for name in ["mach", "ship", "kraken", "x86lean"]:
        print(name, subprocess.check_output(["git", "rev-parse", "HEAD"],
              cwd=candidates / name, text=True).strip())
    rv64(candidates)
    amd64(candidates, cache)
