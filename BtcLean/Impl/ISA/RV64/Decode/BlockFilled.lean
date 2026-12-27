import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Decode.BlockEnd
import BtcLean.Impl.ISA.RV64.Decode.BlockLoop
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Decode.TxMade

/-!
  # The block in memory behind btcd's block reader

  Checked claims:

  * `BlockLoop.filled`: when the loop has read all transactions, the structure is the block with
    these transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go

/-- The structure at `a` is the block with the header `h` and the transactions `txs`. Its objects
are the ranges `N`. The reader at `b` has the input `rest` left. -/
structure BlockFilled (G : Program) (S : Given) (m₀ heap : Memory) (a b : Word) (h : BlockHeader)
    (txs : List Tx) (rest : List UInt8) (N : List (Word × Nat)) : Prop where
  /-- The block. -/
  made : ∀ x : BtcLean.Block, x.header = h → x.txs.val = txs →
    BlockAt G (S.keep heap ((a, 128) :: N)) a x
  /-- The objects do not meet. -/
  pairs : N.Pairwise Apart
  /-- They are new. -/
  fresh : ∀ q ∈ N, Fresh G m₀ heap [] q
  /-- The reader is behind the block. -/
  buffer : BufferAt G S heap b rest

variable {G : Program} {S : Given} {r : Nat → Word} {m₀ m heap : Memory} {A : Activation}
  {given : List (Word × Nat)} {p a d : Word} {n : Nat} {h : BlockHeader} {txs : List Tx}
  {s : Arena} {N : List (Word × Nat)} {left k : Nat} {bs : List UInt8}

/-- When the loop has read all transactions, the structure is the block. -/
theorem BlockLoop.filled (l : BlockLoop G S r m₀ A given p a d n h txs s N left k m bs)
    (msg : Owned G.p.readable G.p.writable 8 (r 10, 128)) (all : txs.length = n)
    (still : Still S.I S.start heap) (same : ∀ q ∈ blockKept r d n N, Same q m heap)
    (live : ∀ q ∈ blockKept r d n N, ∀ x, Hits q x → G.heap.live heap x) :
    BlockFilled G S m₀ heap (r 10) (r 12) h txs bs ((d, 8 * n) :: N) := by
  have array : (d, 8 * n) ∈ blockKept r d n N := .head _
  have block : (r 10, 128) ∈ blockKept r d n N := .tail _ (.tail _ (.head _))
  have others : ∀ q ∈ N, q ∈ blockKept r d n N := fun q mem => List.mem_append_right _ mem
  have few := l.few
  refine ⟨fun x eq txs_eq => ?_, List.pairwise_cons.mpr ⟨fun q mem => ?_, ?_⟩, fun q mem => ?_, ?_⟩
  · have own : Within (S.keep heap ((r 10, 128) :: (d, 8 * n) :: N)).I (r 10, 128) :=
      keep_within (.head _)
    have field {o w : Nat} {v : Word} (part : Part (r 10 + BitVec.ofNat 64 o, w) (r 10, 128))
        (at_ : readLE m (r 10 + BitVec.ofNat 64 o) w = v) :
        readLE heap (r 10 + BitVec.ofNat 64 o) w = v := ((same _ block).read part).trans at_
    have data : (S.keep heap ((r 10, 128) :: (d, 8 * n) :: N)).data (r 10 + 104#64) = d :=
      field (o := 104) (by region) l.ptr
    refine ⟨msg.toShown, own, ?_, ⟨?_, ?_, n, ?_, ?_, ?_⟩, ?_⟩
    · rw [eq]
      have front : Part (r 10, 104) (r 10, 128) := by region
      exact (l.header.same fun y hit => same _ block y (front y hit)).keep (by region)
        (own.part front)
    · rw [BitVec.add_assoc, txs_eq]
      exact field (o := 112) (by region) l.len
    · rw [txs_eq]
      omega
    · rw [BitVec.add_assoc]
      exact field (o := 120) (by region) l.cap
    · rw [txs_eq]
      omega
    · omega
    · rw [data, txs_eq]
      refine rows_all fun i lt => ?_
      have part : Part (d + BitVec.ofNat 64 (8 * i), 8) (d, 8 * n) :=
        Chain.part_slice (by omega)
      refine ⟨(owned_part l.slots (o := i) (k := 8) (by omega)).toShown,
        (keep_within (.tail _ (.head _))).part part, ?_⟩
      have slot : (S.keep heap ((r 10, 128) :: (d, 8 * n) :: N)).data
          (d + BitVec.ofNat 64 (8 * i)) = readLE m (d + BitVec.ofNat 64 (8 * i)) 8 :=
        (same _ array).read part
      rw [slot]
      exact (extends_more l.now.world.still still (fun q mem => ⟨q, .tail _ (.tail _ mem), .refl⟩)
        fun q mem => same q (others q mem)).tx (l.items i lt)
  · exact (l.hold.away q (List.mem_append_right _ mem) _ (.head _)).symm
  · exact (List.pairwise_append.mp l.pairs).2.1
  · have new : Fresh G m₀ m [] q ∧ q ∈ blockKept r d n N := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨l.fresh _ (.head _), array⟩
      · exact ⟨l.fresh q (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem)))), others q mem⟩
    exact fun x hit => ⟨(new.1 x hit).1, (new.1 x hit).2.1, live q new.2 x hit,
      (new.1 x hit).2.2.2⟩
  · exact l.buffer.same (same _ (.tail _ (.tail _ (.tail _ (.head _)))))

end BtcLean.Impl.ISA.RV64.Decode
