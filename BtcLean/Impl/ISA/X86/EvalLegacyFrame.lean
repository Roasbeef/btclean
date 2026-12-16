import BtcLean.Impl.ISA.X86.EvalLegacyLocals

/-!
  # The saved arguments in the x86-64 SignatureHash frame

  The incoming stack starts 792 bytes above the reserved locals.
  The version occupies its first argument slot. Its four-byte
  load is zero whenever the full supplied word is zero.

  Checked claims:
  * The stack writes preserve every read outside the 792-byte frame.
  * The full method byte can be reloaded from the local copy.
  * The below-limit input index fits its 32-bit argument register.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- All pushes and local writes up through the stack-guard store. -/
def saved (s : State) (sp : Word) : Memory :=
  locals (spills s.mem sp s.regs) sp (s.regs 7) (s.regs 1) (s.regs 8)
    (readLE s.mem (s.fsBase + 40) 8)

/-- Every read outside the 792-byte callee frame sees the original bytes. -/
theorem saved_frame (s : State) (sp : Word) : Scan.Framed s.mem (saved s sp) sp 792 := by
  intro a n gap
  exact (locals_frame _ _ _ _ _ _ a n gap).trans (spills_frame _ _ _ a n gap)

/-- The local word at offset 44 still holds the complete hash type. -/
theorem saved_method (s : State) (sp : Word) {method : UInt8}
    (arg : s.regs 8 = method.toBitVec.zeroExtend 64) :
    resize false (readLE (saved s sp) (sp + 44) 4) = method.toBitVec.zeroExtend 64 := by
  unfold saved locals
  rw [(DisjointRead.atOffsets sp (by decide)).read_store]
  change ((readLE _ _ 4).truncate 32).zeroExtend 64 = _
  rw [Btcd.RiscV.readLE_store32, arg]
  simp [BitVec.zeroExtend, BitVec.truncate]

/-- Loading the low half of a zero version word yields zero. -/
theorem versionZero {a : Word} (h : readLE m a 8 = 0) :
    resize false (readLE m a 4) = 0 := by
  have low : readLE m a 4 = 0 :=
    (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp
      (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp h).1).1).1).1
  rw [low]
  rfl

/-- The actual input index fits in the low 32 bits. -/
theorem indexLow {i : Nat} (fits : i < 2 ^ 32) :
    ((word i).truncate 32).zeroExtend 64 = word i := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
