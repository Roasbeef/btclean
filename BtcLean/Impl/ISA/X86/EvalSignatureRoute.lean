import BtcLean.Impl.ISA.X86.EvalSignatureMeasure

/-!
  # Core x86-64 chooses a signature push width

  The signature length is a byte count. The builder's unsigned
  comparisons against 75, 255 and 65535 separate a direct push,
  PUSHDATA1 and PUSHDATA2 for the live interpreter range.

  Checked claims:
  * At most 520 bytes never take the PUSHDATA4 arm.
  * The three accepted lengths reach their respective marker stores.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

/-- The starting offset of the first marker store in the builder. -/
def markerPC (n : Nat) : Word :=
  if n < 76 then 60 else if n ≤ 255 then 281 else 393

/-- The actual comparisons reach the corresponding marker store and
preserve the arguments and the full signature length. -/
theorem route (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (len : r 2 = word n) (bound : n ≤ 520) :
    CheckedArrives p ⟨base + 50, r, f, m, fs⟩ (fun t =>
      t.pc = base + markerPC n ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  x86_block code
  rw [len, Barrier.above, size]
  by_cases direct : n < 76
  · rw [ite_eq_right (by simpa using (show n ≤ 75 by omega))]
    exact ⟨(ex.2 60 (by decide +kernel)).1, _, .refl,
      by simp [markerPC, direct], rfl, rfl, rfl⟩
  rw [ite_eq_left (by simpa using (show 75 < n by omega))]
  x86_block code
  rw [len, Barrier.above, size]
  by_cases small : n ≤ 255
  · rw [ite_eq_right (by simpa using small)]
    exact ⟨(ex.2 281 (by decide +kernel)).1, _, .refl,
      by simp [markerPC, direct, small], rfl, rfl, rfl⟩
  rw [ite_eq_left (by simpa using Nat.gt_of_not_le small)]
  x86_block code
  rw [len, Barrier.above, size, ite_eq_right (by simpa using (show n ≤ 65535 by omega))]
  exact ⟨(ex.2 393 (by decide +kernel)).1, _, .refl,
    by simp [markerPC, direct, small], rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
