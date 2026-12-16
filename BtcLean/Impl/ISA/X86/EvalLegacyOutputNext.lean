import BtcLean.Impl.ISA.X86.EvalLegacyOutputTest

/-!
  # Advancing the output array

  The measured return link leads to an increment of EBX and a
  40-byte increment of RBP. Both fit the output array bound.

  Checked claims:
  * The output index and byte displacement advance together.
  * Equality with R12D selects the lock-time continuation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

private theorem narrow {j : Nat} (bound : j ≤ 2 ^ 17) :
    ((word j).truncate 32).zeroExtend 64 = word j := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.truncate,
    BitVec.zeroExtend]
  omega

/-- Each complete row advances the index and byte offset once.
Equality with the full count leaves the loop at +981. -/
theorem outputNext {j n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (index : r 3 = word j) (offset : r 5 = word (40 * j))
    (count : r 12 = word n) (active : j < n) (bound : n ≤ 2 ^ 17) :
    CheckedArrives p ⟨base + 2089, r, f, m, fs⟩ (fun t =>
      t.pc = (if j + 1 = n then base + 981 else base + 2061) ∧
      t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 15 = r 15 ∧
      t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧
      t.regs 3 = word (j + 1) ∧ t.regs 5 = word (40 * (j + 1))) := by
  x86_block code
  x86_block code
  have idx : word j + 1 = word (j + 1) := (BitVec.ofNat_add ..).symm
  have pos : word (40 * j) + 40 = word (40 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  have eq : (word n == word (j + 1)) = true ↔ j + 1 = n := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]
    simp only [word, BitVec.toNat_ofNat]
    omega
  simp only [index, offset, count, narrow bound, narrow (j := j + 1) (by omega), idx, pos, eq]
  split_ifs
  · exact ⟨(ex.2 981 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, count, rfl, rfl, rfl⟩
  exact ⟨(ex.2 2061 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, count, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
