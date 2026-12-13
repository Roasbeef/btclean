import BtcLean.Impl.ISA.Core.Output

/-!
  # Byte copies in the linked token reader

  The existing buffer and the newly allocated buffer use different
  loops. Both preserve reads outside the destination and extend a copy
  of the original source by exactly one byte per iteration.

  Checked claims:
  * With nonoverlapping ranges, a byte store extends the matching prefix
    and preserves the remaining input.
  * Comparing word indices or advanced pointers detects exactly the end
    of a represented payload.
  * A checked step for each index gives a finite trace for the whole copy.
-/

namespace BtcLean.Impl.ISA.Core.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first i destination bytes match the original source, and all
reads outside the n destination bytes retain their original values. -/
def Prefix (m out : Memory) (src dst : Word) (n i : Nat) : Prop :=
  Framed m out dst n ∧ ∀ j, j < i → out (dst + word j) = m (src + word j)

variable {m out : Memory} {src dst : Word} {n i : Nat}

/-- No bytes need to match initially. -/
theorem start : Prefix m m src dst n 0 := ⟨fun _ _ _ => rfl, fun _ h => by omega⟩

/-- Incrementing a word index agrees with taking the next natural index. -/
theorem succWord (i : Nat) : word i + 1 = word (i + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- The word index comparison distinguishes every offset up to n. -/
theorem word_eq (bound : n < 2 ^ 31) (hi : i ≤ n) : word n = word i ↔ n = i := by
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]

/-- The pointer comparison distinguishes every offset up to n as well. -/
theorem ptr_eq (dst : Word) (bound : n < 2 ^ 31) (hi : i ≤ n) :
    dst + word n = dst + word i ↔ n = i := by
  rw [← word_eq bound hi, BitVec.add_comm dst, BitVec.add_comm dst]
  exact ⟨fun h => by simpa only [BitVec.add_sub_cancel] using congrArg (· - dst) h,
    fun h => by rw [h]⟩

/-- A byte arrives at its index while all earlier bytes remain in place. -/
theorem Prefix.advance (h : Prefix m out src dst n i)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (hi : i < n) :
    Prefix m (storeLE 1 out (dst + word i) (readLE out (src + word i) 1)) src dst n (i + 1) := by
  refine ⟨Framed.write ?_ h.1, ?_⟩
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    exact hi
  intro j hj
  by_cases same : i = j
  · subst j
    rw [readByte, h.1.byte apart hi]
    simp [storeLE, BitVec.truncate, BitVec.zeroExtend]
  · have ne : dst + word i ≠ dst + word j := by
      rw [Ne, ptr_eq dst (by omega) (by omega)]
      exact same
    have off : ¬ (dst + word j - (dst + word i)).toNat < 1 := by
      intro lt
      have zero : dst + word j - (dst + word i) = 0 := by
        apply BitVec.eq_of_toNat_eq
        change _ = 0
        omega
      rw [BitVec.sub_eq_iff_eq_add] at zero
      exact ne (zero.trans (BitVec.zero_add _)).symm
    exact (ite_eq_right off).trans (h.2 j (by omega))

/-- Copying n bytes from a represented range gives exactly the first
n bytes of that range, provided the range contains at least n bytes. -/
theorem Prefix.contents {bytes : List UInt8} {stop : Word}
    (h : Prefix m out src dst n n) (view : ScriptRange m src stop bytes)
    (fit : n ≤ bytes.length) (j : Nat) (hj : j < (bytes.take n).length) :
    out (dst + word j) = (bytes.take n)[j].toBitVec := by
  have lt : j < n := by simpa [List.length_take, Nat.min_eq_left fit] using hj
  rw [h.2 j lt, view.contents j (by omega), List.getElem_take]

/-- Concatenating a finite trace for each successive byte reaches the
invariant at n. No more iterations are needed there. -/
theorem run {α : Type} {rel : α → α → Prop} (inv : Nat → α → Prop) (s : α)
    (init : inv 0 s)
    (advance : ∀ i, i < n → ∀ t, inv i t →
      ∃ u, Relation.ReflTransGen rel t u ∧ inv (i + 1) u) :
    ∃ t, Relation.ReflTransGen rel s t ∧ inv n t := by
  suffices h : ∀ i, i ≤ n → ∃ t, Relation.ReflTransGen rel s t ∧ inv i t from h n le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨s, .refl, init⟩
  | succ i ih =>
    obtain ⟨t, path, state⟩ := ih (by omega)
    obtain ⟨u, next, after⟩ := advance i hi t state
    exact ⟨u, path.trans next, after⟩

end BtcLean.Impl.ISA.Core.Copy
