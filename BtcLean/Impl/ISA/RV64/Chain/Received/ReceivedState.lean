import BtcLean.Impl.ISA.RV64.Chain.Received.Counted
import BtcLean.Impl.ISA.RV64.Chain.Received.DequeAt
import BtcLean.Impl.ISA.RV64.Chain.Received.PairsAt
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedSite

/-!
  # The state of the loop of `ReceivedBlockTransactions` of Core on RV64

  Core keeps the blocks that have all their predecessors in a queue, and the blocks that wait for
  a predecessor in a map. This is what holds when the loop takes the block `x`: `x` is no longer
  in the queue, and the queue has the blocks `q`. `own` gives the number of transactions of each
  block, `key` and `val` give the block that a node of the map waits for and the block that
  waits.

  Checked claims:
  * `ReceivedState` says where the data lies and what the blocks that are left have in common.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The memory that the loop may write: the stack, the lock, the arrival counter, the entries,
both sets and the ranges `X` of the map and the queue. -/
def receivedParts (S : Word × Nat) (K : ChainPlace) (V : ChainView) (X : List (Word × Nat)) :
    List (Word × Nat) :=
  S :: (mainLock, 40) :: (K.chainman + 3220#64, 4) :: (K.known.map (·, 152) ++
    setParts (K.state + 160#64) V.tips.list ++ setParts (K.manager + 128#64) V.changed.list ++ X)

/-- The state of the loop with the block `x` in hand and the blocks `q` in the queue. The frame of
the function starts at `u2`, and the next arrival number is `n`. -/
structure ReceivedState (p : Permissions) (lib : Library) (H : Heap (Data p)) (f g u2 : Word)
    (own key val : Word → Word) (K : ChainPlace) (V : ChainView) (t : Shape) (s : DequeShape)
    (x : Word) (q : List Word) (n : Nat) (m : Memory) : Prop where
  /-- The chain selection. -/
  selection : SelectionAt p H (u2 - 4272#64, 4672) K V m
  /-- Where the other data lies. -/
  around : ReceivedSite p lib H f g (u2 - 4272#64, 4672) K V
    (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail) m
  /-- The queue. -/
  queue : DequeAt p H (u2 + 184#64) s q m
  /-- The map of the waiting blocks. -/
  map : PairsAt p H (K.chainman + 2600#64) t key val m
  /-- The map is apart from the blocks of the queue. -/
  cross : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list,
    ∀ b ∈ (dequeParts (u2 + 184#64) s).tail, Apart a b
  /-- The number of nodes of the map. -/
  count : readLE m (K.chainman + 2600#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length
  /-- The frame holds the block in hand. -/
  block : readLE m (u2 + 48#64) 8 = x
  /-- The arrival counter. -/
  counter : readLE m (K.chainman + 3220#64) 4 = BitVec.ofNat 64 n
  /-- The counter does not overflow. -/
  few : n + q.length + t.list.length + 1 < 2 ^ 31
  /-- The queue is not too long. -/
  short : q.length + t.list.length + 1 < 2 ^ 24
  /-- The table of the queue is not too large. -/
  small : s.size < 2 ^ 26
  /-- No block is left twice. -/
  nodup : (x :: (q ++ t.list.map val)).Nodup
  /-- The blocks that are left are known entries and no candidates. -/
  blocks : ∀ y ∈ x :: (q ++ t.list.map val), y ∈ K.known ∧ y ∉ V.tips.list.map V.key ∧
    readLE m (y + 72#64) 4 = own y ∧ Owned p.readable p.writable 8 (y, 152)
  /-- The block in hand has no number for its chain yet, or the right one. -/
  first : K.tree.txs x = 0#64 ∨ K.tree.txs x = countAt own K.tree.prev K.tree.txs x
  /-- The other blocks have none. -/
  later : ∀ y ∈ q ++ t.list.map val, K.tree.txs y = 0#64
  /-- The previous blocks of the block in hand and of the queue are known. -/
  prev : ∀ y ∈ x :: q, K.tree.prev y ≠ 0#64 → K.tree.prev y ∈ K.known
  /-- A waiting block waits for its previous block. -/
  links : ∀ a ∈ t.list, K.tree.prev (val a) = key a
  /-- The tip of the active chain is known and it is not a block that is left. -/
  tip : ∀ k, V.active.getLast? = some k → k ∈ K.known ∧ k ∉ x :: (q ++ t.list.map val)

end BtcLean.Impl.ISA.RV64.Chain
