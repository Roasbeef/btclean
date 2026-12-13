import BtcLean.Impl.ISA.X86.Decode
import BtcLean.Impl.ISA.FinalityImages

/-!
  # Boundaries of the linked x86-64 finality functions

  Linear decoding covers every byte including padding. A second pass checks
  every local branch destination against the computed instruction starts.
  Any direct call is reported separately at its linked address.

  Checked claims:
  * The streaming scan agrees with individual decodes at each instruction.
  * The fork has 41 complete instructions with no calls.
  * Core has 35 complete instructions and one relative call to 0x59c40.
  * Every direct jump in each function lands on an instruction boundary.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.FinalityImages

private def sweepFrom (bytes : List (BitVec 8)) (off size : Nat) :
    Nat → Option (List (Nat × Nat × Instruction))
  | 0 => if off = size then some [] else none
  | fuel + 1 => do
    if off = size then return []
    let (op, width) ← decodeFrom bytes off size
    let next := off + width
    return (off, next, op) :: (← sweepFrom (bytes.drop width) next size fuel)

/-- Decode a symbol up to its exact end and record each start and next offset. -/
def sweep (code : Array (BitVec 8)) (off fuel : Nat) : Option (List (Nat × Nat × Instruction)) :=
  sweepFrom (code.toList.drop off) off code.size fuel

/-- Each cursor step records exactly the operation and width selected by
the memory-fetching decoder, then resumes at the next instruction. -/
theorem sweep_step (code : Array (BitVec 8)) (off fuel : Nat) :
    sweep code off (fuel + 1) = (do
      if off = code.size then return []
      let (op, width) ← decodeAt code off
      let next := off + width
      return (off, next, op) :: (← sweep code next fuel)) := by
  simp only [sweep, sweepFrom, decodeAt, List.drop_drop]

/-- Return the number of complete instructions and the linked destinations
of direct calls. Fail if any jump leaves the symbol or lands inside an instruction. -/
def checkBranches (base : BitVec 64) (code : Array (BitVec 8)) : Option (Nat × List Int) := do
  let ops ← sweep code 0 code.size
  let starts := ops.map fun line => Int.ofNat line.1
  let mut calls := []
  for (_, next, op) in ops do
    match op with
    | .jmpReg .. | .jmpMem .. => failure
    | .jmp disp | .jcc _ disp => guard (starts.contains (Int.ofNat next + disp))
    | .call disp => calls := (Int.ofNat base.toNat + Int.ofNat next + disp) :: calls
    | _ => pure ()
  return (ops.length, calls.reverse)

set_option maxRecDepth 16384 in
/-- All 41 btcd instructions decode, each jump targets an instruction start
and the symbol contains no calls. -/
theorem btcd_boundaries : checkBranches btcdAMD64Entry btcdAMD64 = some (41, []) := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- All 35 Core instructions decode and each jump targets an instruction start.
The only direct call targets the linked PLT entry at 0x59c40. -/
theorem core_boundaries : checkBranches coreAMD64Entry coreAMD64 = some (35, [0x59c40]) := by
  decide +kernel

-- Reject a partial ENDBR64, an FS load missing the last displacement byte,
-- and a truncated CALL at the end of the linked Core image.
example : decodeAt (coreAMD64.extract 0 3) 0 = none ∧
    decodeAt (coreAMD64.extract 0 21) 13 = none ∧
    decodeAt (coreAMD64.extract 0 123) 119 = none := by decide +kernel

-- The first conditional jump in btcd normally reaches the start of MOV.
-- Moving its destination one byte forward must invalidate the boundary check.
example : checkBranches btcdAMD64Entry (btcdAMD64.set! 16 0x51) = none := by decide +kernel

end BtcLean.Impl.ISA.X86
