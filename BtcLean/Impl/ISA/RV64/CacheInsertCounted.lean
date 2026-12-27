import BtcLean.Impl.ISA.RV64.CacheInsertFill
import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The places after a move in Core's signature cache on RV64

  After a move the code computes the eight places of the new current entry and
  counts the move.

  Checked claims:
  * All places are indices of the table.
  * The counter goes up by one.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs read_four scaled)
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {size n w : Nat} {o v c : Word}
  {m : Memory}

/-- The first `n` places and the number of moves are in the frame. -/
def Counted (size : Nat) (sp : Word) (n : Nat) (c : Word) (m : Memory) : Prop :=
  Locs size (sp + 136#64) n m ∧ readLE m (sp + 48#64) 8 = c

/-- A store to another part of the frame. -/
theorem Counted.skip (h : Counted size sp n c m)
    (one : ∀ i : Fin (4 * n), w ≤ (136#64 + BitVec.ofNat 64 i.val - o).toNat)
    (two : ∀ i : Fin 8, w ≤ (48#64 + BitVec.ofNat 64 i.val - o).toNat) :
    Counted size sp n c (storeLE w m (sp + o) v) :=
  ⟨h.1.skip (.atOffsets _ one), (DisjointRead.read_store (.atOffsets _ two) _ _).trans h.2⟩

/-- The store of the number of moves. -/
theorem Counted.count (h : Counted size sp n c m)
    (one : ∀ i : Fin (4 * n), 8 ≤ (136#64 + BitVec.ofNat 64 i.val - 48#64).toNat) :
    Counted size sp n v (storeLE 8 m (sp + 48#64) v) :=
  ⟨h.1.skip (.atOffsets _ one), Scan.read_eight ..⟩

/-- The two halves of a word that the code puts together. -/
theorem halves {a b : Word} (left : a.toNat < 2 ^ 32) :
    ((a &&& 0xffffffff#64) ||| (b <<< 32)) &&& 0xffffffff#64 = a ∧
      ((a &&& 0xffffffff#64) ||| (b <<< 32)) >>> 32 = b &&& 0xffffffff#64 := by
  have : a < 0x100000000#64 := left
  constructor <;> bv_decide

/-- The store of two places. -/
theorem Counted.pair (h : Counted size sp n c m) (few : n < 7) (at_ : o = 136#64 + word (4 * n))
    {x y : Word} (one : x.toNat < 2 ^ 32) (two : y.toNat < 2 ^ 32) (small : size < 2 ^ 31)
    (pos : 0 < size) : Counted size sp (n + 2) c (storeLE 8 m (sp + o)
      (((x * word size) >>> 32 &&& 0xffffffff#64) |||
        ((y * word size) >>> 32) <<< 32)) := by
  have left := scaled small pos one
  have right := scaled small pos two
  have both := halves (a := (x * word size) >>> 32) (b := (y * word size) >>> 32) (by omega)
  refine ⟨h.1.pair few (by rw [at_, BitVec.add_assoc]) (by rw [both.1]; exact left) ?_, ?_⟩
  · rw [both.2, BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_left right
  · refine (DisjointRead.read_store (.atOffsets _ fun i => ?_) _ _).trans h.2
    have := i.isLt
    rw [at_, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.CacheInsert
