import BtcLean.Impl.ISA.X86.EvalSignatureWord
import BtcLean.Impl.ISA.Core.Copy

/-!
  # Exact relocation of the canonical header

  Both multi-byte headers use one byte followed by a two-byte
  transfer. The latter write either replaces the first byte with
  the same value or immediately follows it.

  Checked claims:
  * All old header bytes are present in the fresh buffer.
  * The transfers preserve reads outside the header's exact width.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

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

/-- A one-byte header needs no second write. Longer headers copy
the final two bytes from the original object. -/
def relocated (m : Memory) (script data : Word) (h : Nat) : Memory :=
  let first := firstAt m script data
  if h = 1 then first else lastAt first script data h

private theorem readPair (m heap : Memory) (script data : Word) (i : Nat) (hi : i < 2) :
    storeLE 2 heap data (readLE m script 2) (data + word i) = m (script + word i) := by
  have off : data + word i - data = word i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [storeLE, off, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    ite_eq_left hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE]

/-- In all three cases the checked writes copy exactly the original
header and only touch the first h bytes of the destination. -/
theorem relocated_prefix (m : Memory) (apart : DisjointRead data h script h)
    (pos : 0 < h) (small : h ≤ 3) :
    Copy.Prefix m (relocated m script data h) script data h h := by
  have first : Copy.Prefix m (firstAt m script data) script data h 1 := by
    simpa [firstAt, word] using (Copy.start (m := m)).advance apart (by omega) pos
  unfold relocated
  by_cases one : h = 1
  · subst h
    exact first
  rw [ite_eq_right one, lastAt]
  have fits : h - 2 + 2 ≤ h := by omega
  rw [first.1 _ _ (apart.field (h - 2) 2 fits)]
  refine ⟨Scan.Framed.write ?_ first.1, ?_⟩
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fits
  intro i hi
  by_cases prev : i < h - 2
  · have zero : i = 0 := by omega
    have three : h = 3 := by omega
    subst i h
    have kept := first.2 0 (by decide)
    simp only [word, BitVec.add_zero] at kept ⊢
    simp [storeLE, kept]
  have index : word i = word (h - 2) + word (i - (h - 2)) := by
    rw [word, word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
  rw [index, ← BitVec.add_assoc data, ← BitVec.add_assoc script]
  exact readPair _ _ _ _ _ (by omega)

end BtcLean.Impl.ISA.X86.Eval.Signature
