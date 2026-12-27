import BtcLean.Impl.ISA.RV64.Chain.HoldNext
import BtcLean.Impl.ISA.RV64.Chain.OrphanEntry
import BtcLean.Impl.ISA.RV64.Chain.OrphanFrame
import BtcLean.Impl.ISA.RV64.Chain.OrphanQueue
import BtcLean.Impl.ISA.RV64.Chain.OrphanState
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode

/-!
  # What the loop of btcd's processOrphans keeps

  Checked claims: none. This module has the invariant of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The state between two steps of the loop. The array of hashes is at `p`, has room for `cap`
of them and holds `Ks`. The blocks behind the hashes `pending` can still be accepted: these are
`Ks` and the hash that the function has taken out. The new arrays are in `A`. -/
structure OrphanLoop (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView)
    (E : OrphanEntry) (S : Given) (H : HoldSite) (A : List (Word × Nat)) (s : BestStore)
    (t : Word) (W : Word → Word) (c : CoinState) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (ms os : List (Word × Nat)) (k : Nat) (P : Orphans)
    (es : List Orphan) (count nodes e : Nat) (p : Word) (cap : Nat) (Ks pending : List Hash256)
    (q : Nat → Word) (m : Memory) : Prop where
  /-- The index, the pool, the waiting blocks and the best chain. -/
  state : OrphanState G V C O S H
    (orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field)) s t W c f T ms os k P es count
    nodes E.depth e q m
  /-- The BlockChain and the stack are the same. -/
  site : H.b = E.site.b ∧ H.i = E.site.i ∧ H.v = E.site.v ∧ H.sp = E.site.sp
  /-- The return from here is the return from the call. -/
  next : HoldNext G E.site H.entry H.old
  /-- Nothing that was alive at the call has died. -/
  alive : ∀ x, G.heap.live E.site.entry.mem x → G.heap.live H.entry.mem x
  /-- The new inputs. -/
  news : ∃ N, NewInputs G E.site.entry.mem E.inputs S N
  /-- The code is unchanged. -/
  code : ProcessCode G C O m
  /-- The array of hashes. -/
  queue : HashQueue G S m p cap Ks
  /-- It is a part of the array of the frame or of a new array. -/
  array : ∃ u ∈ (E.site.sp + 144#64, 80) :: A, Part (p, 8 * cap) u
  /-- The return address. -/
  link : readLE m E.site.sp 8 = E.ret
  /-- The BlockChain. -/
  chain : readLE m (E.site.sp + 232#64) 8 = E.site.b
  /-- The flags. -/
  flags : readLE m (E.site.sp + 248#64) 4 = E.flags
  /-- No block leaves the database. -/
  stored : ∀ K B, E.coins.stored K = some B → c.stored K = some B
  /-- Each new block of the database is a block that waited. -/
  only : ∀ K B, c.stored K = some B → E.coins.stored K = some B ∨
    ∃ o ∈ E.waiting, o.block = B ∧ B.header.hash = K
  /-- The pool only loses blocks. -/
  pool : ∀ K x, P K = some x → E.pool K = some x
  /-- A block that has left the pool is in the database. -/
  gone : ∀ K x B, E.pool K = some (x, B) → P K = none → c.stored K = some B
  /-- No block comes to the list of the waiting blocks. -/
  sub : ∀ o ∈ es, o ∈ E.waiting
  /-- The number of coins. -/
  coins : count + es.length * E.step ≤ E.count + E.waiting.length * E.step
  /-- The number of nodes. -/
  size : nodes + es.length ≤ E.nodes + E.waiting.length
  /-- There is enough of the budget for the blocks that still wait. -/
  cost : es.length * E.unit G O ≤ e
  /-- The pending hashes are in the database. -/
  queued : ∀ K ∈ pending, c.stored K ≠ none
  /-- There are not too many of them. -/
  few : pending.length + 2 * es.length ≤ 2 * E.waiting.length + 1
  /-- No block waits for the new block or for a new block of the database, if its hash is not
  pending. -/
  waiting : ∀ K, K = E.hash ∨ (∃ o ∈ E.waiting,
      c.stored o.block.header.hash = some o.block ∧ K = o.block.header.hash) →
    K ∈ pending ∨ ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K

end BtcLean.Impl.ISA.RV64.Chain
