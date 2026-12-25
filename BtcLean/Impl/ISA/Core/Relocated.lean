import BtcLean.Impl.ISA.Core.Output
import BtcLean.Impl.ISA.Initial

/-!
  # Relocating vector headers in a growing Script stack

  Each target copies a header with its own sequence of loads and
  stores. The shared argument needs the three resulting pointer
  fields and a frame for the one destination slot.

  Checked claims:
  * Moving a header preserves the already relocated prefix.
  * The source cursor reaches the end exactly at the last slot.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap next : Memory} {src out : Word} {i count : Nat}

/-- The first i headers moved in order. All reads outside these
destination headers still see the original memory. -/
def Relocated (m heap : Memory) (src out : Word) (i : Nat) : Prop :=
  Scan.Framed m heap out (24 * i) ∧
  ∀ j, j < i → ∀ a b c,
    Output.Header m (src + word (24 * j)) a b c →
    Output.Header heap (out + word (24 * j)) a b c

/-- Copying the next header preserves the earlier ones and leaves
all bytes outside the longer destination prefix unchanged. -/
theorem Relocated.advance (prev : Relocated m heap src out i)
    (apart : DisjointRead out (24 * count) src (24 * count))
    (more : i < count) (bounded : count ≤ 1024)
    (now : Scan.Framed heap next (out + word (24 * i)) 24)
    (copied : ∀ a b c, Output.Header heap (src + word (24 * i)) a b c →
      Output.Header next (out + word (24 * i)) a b c) :
    Relocated m next src out (i + 1) := by
  constructor
  · intro a k away
    exact (now a k (away.storeField (24 * i) 24 (by omega))).trans
      (prev.1 _ _ (fun j hj => le_trans (by omega) (away j hj)))
  intro j hj a b c head
  by_cases same : j = i
  · subst j
    have old : DisjointRead out (24 * i) (src + word (24 * i)) 24 := by
      intro k hk
      exact le_trans (by omega) (apart.field (24 * i) 24 (by omega) k hk)
    exact copied a b c (head.after fun k hk => prev.1 _ _ (old.field k 8 hk))
  have before : DisjointRead out (24 * i) (out + word (24 * i)) 24 := by
    intro k hk
    rw [BitVec.add_assoc, BitVec.add_comm out, BitVec.add_sub_cancel,
      word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have slot := before.flip.field (24 * j) 24 (by omega)
  exact (prev.2 j (by omega) a b c head).after fun k hk => now _ _ (slot.field k 8 hk)

/-- Advancing by one header reaches the next slot in the vector. -/
theorem Relocated.advanceSlot (a : Word) (i : Nat) :
    a + word (24 * i) + 24 = a + word (24 * (i + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, word, word, BitVec.ofNat_add]
  rfl

/-- Two cursors in a stack of at most 1,024 headers agree exactly
when their slot indices agree. -/
theorem Relocated.sameSlot (a : Word) (le : i ≤ count) (bound : count ≤ 1024) :
    a + word (24 * i) = a + word (24 * count) ↔ i = count := by
  constructor
  · intro eq
    have small (j : Nat) (hj : j ≤ 1024) :
        (a + word (24 * j) - a).toNat = 24 * j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 24 hj) (by decide))
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
    exact (small i (le.trans bound)).symm.trans
      ((congrArg (fun v => (v - a).toNat) eq).trans (small count bound))
  · rintro rfl
    rfl

end BtcLean.Impl.ISA.Core
