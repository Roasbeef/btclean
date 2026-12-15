import BtcLean.Impl.ISA.X86.EvalCheckerBounds
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # Determining the expected key length from the first byte

  The checker tests two adjacent byte ranges and one separate tag
  before it compares the vector length. A size classification only
  determines which length, if any, can proceed to the key copy.

  Checked claims:
  * A compressed key selects the 33-byte case and an uncompressed
    or hybrid key selects the 65-byte case.
  * Unsupported tags lead straight to the false-result block.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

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

/-- The selected instruction offset separates 33-byte, 65-byte
and unsupported public key tags. -/
def keyRoute (tag : UInt8) : Nat :=
  if Spend.keySize tag = 33 then 560 else if Spend.keySize tag = 65 then 104 else 91

private def low (tag : UInt8) (offset : Word) :=
  ((tag.toBitVec.zeroExtend 64 + offset).truncate 32).zeroExtend 64 <<< 56

private def pair (tag : UInt8) (offset : Word) :=
  let one := ((1 : BitVec 8).zeroExtend 64) <<< 56
  decide ((low tag offset).toNat < one.toNat) || low tag offset == one

private def four (tag : UInt8) :=
  (tag.toBitVec.zeroExtend 64 <<< 56) == ((4 : BitVec 8).zeroExtend 64 <<< 56)

private def byTests (tag : UInt8) : Nat :=
  if pair tag (-2) then 560 else if pair tag (-6) then 104 else if four tag then 104 else 91

/-- The two unsigned comparisons on CL and equality on DL classify
every byte exactly as the independent key-size function does. -/
private theorem tagTests (tag : UInt8) : keyRoute tag = byTests tag := by
  have all : ∀ i : Fin 256, keyRoute ⟨⟨i⟩⟩ = byTests ⟨⟨i⟩⟩ := by decide +kernel
  exact all tag.toBitVec.toFin

/-- The checked byte load and tag tests select the corresponding block,
preserving the same endpoints and the method's saved arguments. -/
theorem select (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (tag : UInt8) (val : m (r 6) = tag.toBitVec) (read : UserSpan p.readable (r 6) 1)
    (ver : r 8 = 0) :
    CheckedArrives p ⟨base + 54, r, f, m, fs⟩ (fun t =>
      t.pc = base + word (keyRoute tag) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = r 0 ∧ t.regs 6 = r 6 ∧ t.regs 5 = r 5 ∧ t.regs 4 = r 4 ∧
      t.regs 12 = r 12 ∧ t.regs 3 = r 7 ∧ t.regs 14 = r 1 ∧ t.regs 13 = 0) := by
  x86_block code
  simp only [addZero, zeroAdd, Btcd.RiscV.readByte, val, ver]
  refine ⟨read, ?_⟩
  rw [tagTests, byTests]
  split
  · rename_i comp
    have small : pair tag (-2) = true := comp
    rw [ite_eq_left small]
    exact ⟨(ex.2 560 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i comp
  have large : ¬ pair tag (-2) = true := comp
  rw [ite_eq_right large]
  x86_block code
  simp only [zeroAdd]
  split
  · rename_i hybrid
    have yes : pair tag (-6) = true := hybrid
    rw [ite_eq_left yes]
    exact ⟨(ex.2 104 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i hybrid
  have no : ¬ pair tag (-6) = true := hybrid
  rw [ite_eq_right no]
  x86_block code
  split
  · rename_i plain
    have yes : four tag = true := plain
    rw [ite_eq_left yes]
    exact ⟨(ex.2 104 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i plain
  have no : ¬ four tag = true := plain
  rw [ite_eq_right no]
  exact ⟨(ex.2 91 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
