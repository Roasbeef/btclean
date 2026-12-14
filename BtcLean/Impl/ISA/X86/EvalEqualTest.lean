import BtcLean.Impl.ISA.X86.EvalEqualRequest

/-!
  # Testing the x86-64 comparison result

  The C result is a signed integer in EAX. Its high register bits
  are unconstrained. Only the low byte of R13 records equality.

  Checked claims:
  * TEST EAX, SETE and the rejoin jump set R13B exactly from
    the low 32 bits and preserve the two stack bounds.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}


private def zeroPiece := isa_region coreAMD64EvalScript 18118 11

/-- The EAX test and jump before the two operand releases. -/
def choose := zeroPiece.val

/-- The three instructions begin at the linked comparison return. -/
theorem choose_eq : choose = region coreAMD64EvalScript 18118 11 := zeroPiece.property

/-- The linked caller records whether EAX is zero in R13B and rejoins
the stack consumer, preserving the two bounds and memory. -/
theorem test (mapped : Mapped (coreAMD64EvalScriptBase + 18118) choose m)
    (ex : UserSpan p.executable (coreAMD64EvalScriptBase + 18118) choose.size) :
    CheckedArrives p ⟨coreAMD64EvalScriptBase + 18118 + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 17771 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = r 3 ∧ t.regs 14 = r 14 ∧
      (t.regs 13).truncate 8 = if (r 0).truncate 32 = 0 then 1 else 0) := by
  x86_block mapped
  refine ⟨show (coreAMD64EvalScriptBase + 17771).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [put, BitVec.zeroExtend, BitVec.truncate]
  have zero (x : BitVec 32) : x.setWidth 64 = 0#64 ↔ x = 0#32 := by
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x)]
    simp [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  simp only [zero]
  split <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Equal
