import RattleBits
import RattleLogic
import RattleControl
import RattleMemory
import RattleCycleRAM
import RattleMapped

/-!
  # Covered instructions in the linked finality image

  Every interval in the checked sweep must have a dispatch rule for
  both decoders. This checks all branch arms, even when the concrete
  input would have skipped an instruction.

  Checked claims:
  * Every covered instruction has a universal dispatch proof.
  * Both tested dialects cover every btcd finality instruction.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open _root_.X86.Decode (Dialect)

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- These cases each have a proof about the real instruction dispatch. -/
def covered (op : Instruction) (i : Instr) : Bool :=
  memoryOK op i || controlOK op i || moveOK op i || arithmeticOK op i ||
    logicOK op i || bitsOK op i

/-- All local processor choices preserve the result of an allowed and
aligned instruction under the ordinary user configuration. -/
theorem covered_sound {op : Instruction} {i : Instr}
    (valid : covered op i = true) (same : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (quiet : Ordinary r)
    (allow : Allowed p s n op) (aligned : Aligned op n s)
    (exec : execute op n s = some t) (target : t.pc.toNat < 2 ^ 47) :
    Handles p s t r cpu i n := by
  simp only [covered, Bool.or_eq_true] at valid
  rcases valid with (((((h | h) | h) | h) | h) | h)
  · exact (memoryOK_sound h same flags pc quiet.flat quiet.shadow allow aligned exec target).handles
  · exact (controlOK_sound h same flags pc quiet.flat exec target).handles
  · exact (moveOK_sound h same flags pc quiet.flat exec).handles
  · exact (arithmeticOK_sound h same pc quiet.flat exec).handles
  · exact logicOK_sound h same pc quiet.flat exec
  · exact bitsOK_sound h same pc quiet.flat exec

/-- A check for dispatch coverage on this exact byte interval. -/
def covers (supports : Instruction → Instr → Bool)
    (code : Array Byte) (d : Dialect) (off stop : Nat) (op : Instruction) : Bool :=
  (decodeBytes d (code.extract off stop).toList).any (supports op)

/-- All instruction intervals in this sweep pass both dispatch checks. -/
def allCovered (supports : Instruction → Instr → Bool) (code : Array Byte) : Bool :=
  (sweep code 0 code.size).any fun ops => ops.all fun (off, stop, op) =>
    covers supports code intel off stop op && covers supports code amd off stop op

/-- Each btcd finality operation has a model rule in both tested dialects. -/
theorem btcd_covered : allCovered covered btcdAMD64 = true := by
  set_option maxRecDepth 131072 in
  set_option maxHeartbeats 3000000 in
  decide +kernel

#assert_axioms covered_sound
#assert_axioms btcd_covered

end BtcLean.Impl.ISA.X86.Rattle
