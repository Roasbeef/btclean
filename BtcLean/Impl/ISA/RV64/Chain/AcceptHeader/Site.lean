import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderIndexAt
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid

/-!
  # A call of `AcceptBlockHeader` in Core on RV64

  Checked claims:
  * `Site.less`: a smaller number of requests has room, too.
  * `Site.after`: the facts hold after a step that returns other blocks of the caller.
  * `Site.later`: the facts hold at a later time, with a changed index.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The stack of the function and of the functions that it calls. -/
abbrev stackOf (r : Nat → Word) : Word × Nat := (r 2 - 17792#64, 17792)

/-- What the caller provides. A0 is the `ChainstateManager` at `c`, A1 the header `x`, A2 the
state and A3 the place for the entry or null. The parameters `P` of the network are at `a`,
and `genesis` is the hash of the first block. The allocator has room for `cost` requests.
The index may use the rights `q`, so that some entries are read-only for the index alone. -/
structure Site (p q : Permissions) (lib : Library) (H : Heap (Data p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (cell a c : Word) (cost : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code and the texts. -/
  code : Code p m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (stackOf r)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 17792#64) 17792
  /-- The first argument. -/
  r10 : r 10 = c
  /-- The header. -/
  header : HeaderAt p (r 11) x m
  /-- The manager and the parameters. -/
  manager : ContextHeader.ManagerAt p c a P m
  /-- The hash of the first block is never written. -/
  first : Given p 1 (a, 32)
  /-- Its value. -/
  firstValue : Spells a genesis.bytes m
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 12) m
  /-- The state is not on the stack. -/
  stateGap : Apart (stackOf r) (r 12, 72)
  /-- The program may write the place for the entry. -/
  place : r 13 ≠ 0#64 → Owned p.readable p.writable 8 (r 13, 8) ∧ H.Owned m (r 13) 8 ∧
    Apart (stackOf r) (r 13, 8) ∧ Apart (r 12, 72) (r 13, 8)
  /-- The index. -/
  index : HeaderIndexAt q H c I m
  /-- The index is apart from the other places. -/
  indexGap : ∀ q ∈ I.parts c, Apart (stackOf r) q ∧ Apart (r 12, 72) q ∧
    (r 13 ≠ 0#64 → Apart (r 13, 8) q)
  /-- The index has the first block. -/
  known : I.Has genesis
  /-- The allocator can grant the blocks. -/
  room : ∃ k, H.room m (k + cost)

variable {p q : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I J : HeaderIndex} {x : BlockHeader} {cell a c : Word}
  {R gone : List (Word × Nat)} {d cost : Nat} {r : Nat → Word} {m heap : Memory}

/-- A smaller number of requests has room, too. -/
theorem Site.less {few : Nat} (site : Site p q lib H P genesis I x cell a c cost r m)
    (le : few ≤ cost) : Site p q lib H P genesis I x cell a c few r m :=
  { site with
    room := site.room.imp fun k all => room_fewer (n := cost - few) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' le]) }

/-- The facts hold at a later time. The index may have changed, and blocks of the caller that
are apart from the arguments may have been returned. -/
theorem Site.after {q' : Permissions} (site : Site p q lib H P genesis I x cell a c (d + cost) r m)
    (step : Since H gone R d m heap) (same : Frozen p m heap)
    (clear : ∀ s ∈ gone, Apart (stackOf r) s ∧ Apart (r 12, 72) s ∧
      (r 13 ≠ 0#64 → Apart (r 13, 8) s))
    (state : FreshState p H (r 12) heap) (index : HeaderIndexAt q' H c J heap)
    (known : J.Has genesis)
    (gap : ∀ s ∈ J.parts c, Apart (stackOf r) s ∧ Apart (r 12, 72) s ∧
      (r 13 ≠ 0#64 → Apart (r 13, 8) s)) :
    Site p q' lib H P genesis J x cell a c cost r heap := by
  have first := site.first
  refine { site with
    host := site.host.frozen same
    code := site.code.frozen same
    stackTaken := fun i lt => step.used _ (site.stackTaken i lt) (outside_iff.mpr
      fun s mem hit => (clear s mem).1 _ (hits_offset lt) hit)
    header := site.header.frozen same
    manager := site.manager.frozen same
    firstValue := Spells.copied site.firstValue (by
      rw [genesis.length_val]
      exact fixed_copy same first.2)
    state := state
    place := fun some => ⟨(site.place some).1, fun i lt => step.used _
      ((site.place some).2.1 i lt) (outside_iff.mpr fun s mem hit =>
        (clear s mem).2.2 some _ (hits_offset lt) hit), (site.place some).2.2⟩
    index := index
    indexGap := gap
    known := known
    room := site.room.imp fun k all => step.room _ (by rwa [Nat.add_assoc, Nat.add_comm cost d]) }

/-- The facts hold at a later time. The index may have changed. -/
theorem Site.later {q' : Permissions}
    (site : Site p q lib H P genesis I x cell a c (d + cost) r m)
    (step : Since H [] R d m heap) (same : Frozen p m heap) (state : FreshState p H (r 12) heap)
    (index : HeaderIndexAt q' H c J heap) (known : J.Has genesis)
    (gap : ∀ s ∈ J.parts c, Apart (stackOf r) s ∧ Apart (r 12, 72) s ∧
      (r 13 ≠ 0#64 → Apart (r 13, 8) s)) :
    Site p q' lib H P genesis J x cell a c cost r heap :=
  site.after step same (by simp) state index known gap

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
