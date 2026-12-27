import BtcLean.Impl.ISA.Core.Relocated

/-!
  # Vector headers of a long stack that are moved

  The lemmas of `Relocated` cover 1024 headers. A witness may give the script
  a longer first stack, so the script loop needs them without that limit.

  Checked claims:
  * `Relocated.advanceMany`: one more header is moved, and the earlier ones
    stay.
  * `Relocated.sameSlotMany`: two addresses in the array are equal exactly if
    their indices are.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open Tokenizer (word)

variable {m heap next : Memory} {src out : Word} {i count : Nat}

/-- One more header is moved, and the earlier ones stay. -/
theorem Relocated.advanceMany (prev : Relocated m heap src out i)
    (apart : DisjointRead out (24 * count) src (24 * count))
    (more : i < count) (bounded : count ≤ 2 ^ 32)
    (now : Scan.Framed heap next (out + word (24 * i)) 24)
    (copied : ∀ a b c, Output.Header heap (src + word (24 * i)) a b c →
      Output.Header next (out + word (24 * i)) a b c) :
    Relocated m next src out (i + 1) := by
  have before : DisjointRead out (24 * i) (out + word (24 * i)) 24 := fun k lt => by
    rw [BitVec.add_assoc, BitVec.add_comm out, BitVec.add_sub_cancel, word, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat]
    omega
  refine ⟨fun a k away => (now a k (away.storeField (24 * i) 24 (by omega))).trans
    (prev.1 _ _ fun j lt => le_trans (by omega) (away j lt)), fun j lt a b c head => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
  · exact (prev.2 j less a b c head).after fun k le =>
      now _ _ ((before.flip.field (24 * j) 24 (by omega)).field k 8 le)
  · have old : DisjointRead out (24 * j) (src + word (24 * j)) 24 := fun k lt =>
      le_trans (by omega) (apart.field (24 * j) 24 (by omega) k lt)
    exact copied a b c (head.after fun k le => prev.1 _ _ (old.field k 8 le))

/-- Two addresses in the array are equal exactly if their indices are. -/
theorem Relocated.sameSlotMany (a : Word) (le : i ≤ count) (bound : count ≤ 2 ^ 32) :
    a + word (24 * i) = a + word (24 * count) ↔ i = count := by
  have value (j : Nat) (small : j ≤ 2 ^ 32) : (a + word (24 * j) - a).toNat = 24 * j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg (fun v => (v - a).toNat) same
  rw [value i (le.trans bound), value count bound] at this
  omega

end BtcLean.Impl.ISA.Core
