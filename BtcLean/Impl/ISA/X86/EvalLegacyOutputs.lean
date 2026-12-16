import BtcLean.Impl.ISA.X86.EvalLegacyCount

/-!
  # The missing-output test in x86-64 SignatureHash

  Only the SINGLE path needs the output count. The two 64-bit
  pointers determine the count including for an empty vector.

  Checked claims:
  * The comparison branches to +2143 exactly when the index has
    no corresponding output. The other path reaches +171.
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

variable {tx : Word} {i : Nat}

/-- The two checked endpoint reads yield the exact output count.
The unsigned bounds test selects the linked missing-output branch
even when the index equals that count. -/
theorem outputs (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (idx : r 14 = word i) (fits : i < 2 ^ 32)
    (header : UserSpan p.readable tx 40)
    (gap : (readLE m (tx + 32) 8).toNat = (readLE m (tx + 24) 8).toNat + 40 * n)
    (small : n ≤ 2 ^ 17) :
    CheckedArrives p ⟨base + 136, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n ≤ i then 2143 else 171) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 15 = tx ∧ t.regs 14 = word i ∧ t.regs 3 = r 3 ∧
      t.regs 9 = r 9 ∧ t.regs 0 = word n) := by
  have compare : ((!decide ((word i).toNat < (word n).toNat)) = true) ↔ n ≤ i := by
    simp only [word, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  x86_block code
  simp only [arg, idx, zeroAdd,
    show -(3689348814741910323 : Word) = 14757395258967641293 from rfl,
    outputCount gap small, compare]
  refine ⟨Spend.xSlot header (by decide), Spend.xSlot header (by decide), ?_⟩
  by_cases missing : n ≤ i
  · rw [ite_eq_left missing, ite_eq_left missing]
    exact ⟨(ex.2 2143 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, arg, idx, rfl, rfl, rfl⟩
  rw [ite_eq_right missing, ite_eq_right missing]
  exact ⟨(ex.2 171 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, arg, idx, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
