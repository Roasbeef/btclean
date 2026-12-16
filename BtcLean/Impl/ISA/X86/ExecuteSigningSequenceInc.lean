import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceTest

/-!
  # Rejoining the two sequence loops

  Checked claims:
  * The back edges feed their respective checked increments,
    preserving the bound and the selected input position.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- Both sequence cursors increment once and return to their
corresponding loop tests without a memory change. -/
theorem signingSequenceInc (short : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 894 else 827),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if short then 897 else 832) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 + 1 ∧ t.regs 1 = r 1 ∧ t.mem = m) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · x86_block mapped 832
    exact ⟨(ex.2 832 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  x86_block mapped 897
  exact ⟨(ex.2 897 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The jump after each sequence write
rejoins the same increment as the skip branch for each mode. -/
theorem signingSequenceJump (short : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 937 else 872),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if short then 894 else 827) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · x86_block mapped
    exact ⟨(ex.2 827 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  x86_block mapped
  exact ⟨(ex.2 894 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
