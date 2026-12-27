import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Site
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call of `AcceptBlockHeader` in Core on x86-64

  Checked claims:
  * `Site.less`: a smaller number of requests has room, too.
  * `Site.later`: the facts hold at a later time, perhaps with another index.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Given HeaderAt HeaderIndex HeaderIndexAt Since Spells
  Spells.copied fixed_copy room_fewer)
open BtcLean.Impl.ISA.RV64.Chain.ContextHeader (ManagerAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the function and of the functions that it calls. -/
abbrev stackOf (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17448)

/-- This stack and the return address. -/
abbrev wholeOf (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17456)

/-- What the caller provides. RDI is the `ChainstateManager` at `c`, RSI the header `x`, RDX
the state and RCX the place for the entry or null. The parameters `P` of the network are at
`a`, and `genesis` is the hash of the first block. The allocator has room for `cost` requests.
The index may use the rights `q`, so that some entries are read-only for the index alone. -/
structure Site (p q : Permissions) (lib : Library) (H : Heap (UserData p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (fs a c : Word) (cost : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code and the texts. -/
  code : Code p m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (stackOf r)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 17448#64) 17456
  /-- The first argument. -/
  r7 : r 7 = c
  /-- The header. -/
  header : HeaderAt (user p) (r 6) x m
  /-- The manager and the parameters. -/
  manager : ManagerAt (user p) c a P m
  /-- The hash of the first block is never written. -/
  first : Given (user p) 1 (a, 32)
  /-- Its value. -/
  firstValue : Spells a genesis.bytes m
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 2) m
  /-- The state is not on the stack. -/
  stateGap : Apart (wholeOf r) (r 2, 72)
  /-- The program may write the place for the entry. -/
  place : r 1 ≠ 0#64 → Owned (reads p) (writes p) 8 (r 1, 8) ∧ H.Owned m (r 1) 8 ∧
    Apart (wholeOf r) (r 1, 8) ∧ Apart (r 2, 72) (r 1, 8)
  /-- The index. -/
  index : HeaderIndexAt q H c I m
  /-- The index is apart from the other places. -/
  indexGap : ∀ q ∈ I.parts c, Apart (wholeOf r) q ∧ Apart (r 2, 72) q ∧
    (r 1 ≠ 0#64 → Apart (r 1, 8) q)
  /-- The index has the first block. -/
  known : I.Has genesis
  /-- The allocator can grant the blocks. -/
  room : ∃ k, H.room m (k + cost)

variable {p q q' : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I J : HeaderIndex} {x : BlockHeader} {fs a c : Word}
  {R gone : List (Word × Nat)} {d cost : Nat} {r : Nat → Word} {m heap : Memory}

/-- A smaller number of requests has room, too. -/
theorem Site.less {few : Nat} (site : Site p q lib H P genesis I x fs a c cost r m)
    (le : few ≤ cost) : Site p q lib H P genesis I x fs a c few r m :=
  { site with
    room := site.room.imp fun k all => room_fewer (n := cost - few) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' le]) }

/-- The facts hold at a later time. The index may have changed, and blocks of the caller that
are apart from the arguments may have been returned. -/
theorem Site.after (site : Site p q lib H P genesis I x fs a c (d + cost) r m)
    (step : Since H gone R d m heap) (same : Frozen (user p) m heap)
    (clear : ∀ s ∈ gone, Apart (wholeOf r) s ∧ Apart (r 2, 72) s ∧
      (r 1 ≠ 0#64 → Apart (r 1, 8) s))
    (back : readLE heap (r 4) 8 = readLE m (r 4) 8) (state : FreshState (user p) H (r 2) heap)
    (index : HeaderIndexAt q' H c J heap) (known : J.Has genesis)
    (gap : ∀ s ∈ J.parts c, Apart (wholeOf r) s ∧ Apart (r 2, 72) s ∧
      (r 1 ≠ 0#64 → Apart (r 1, 8) s)) :
    Site p q' lib H P genesis J x fs a c cost r heap := by
  have first := site.first
  have used {b : Word} {k : Nat} (own : H.Owned m b k) (off : ∀ s ∈ gone, Apart (b, k) s) :
      H.Owned heap b k := fun i lt => step.used _ (own i lt) (outside_iff.mpr fun s mem hit =>
        off s mem _ (hits_offset lt) hit)
  refine { site with
    code := site.code.frozen same
    link := back ▸ site.link
    stackTaken := used site.stackTaken fun s mem => (clear s mem).1
    header := site.header.frozen same
    manager := site.manager.frozen same
    firstValue := Spells.copied site.firstValue (by
      rw [genesis.length_val]
      exact fixed_copy same first.2)
    state := state
    place := fun some => ⟨(site.place some).1, used (site.place some).2.1 fun s mem =>
      (clear s mem).2.2 some, (site.place some).2.2⟩
    index := index
    indexGap := gap
    known := known
    room := site.room.imp fun k all => step.room _ (by rwa [Nat.add_assoc, Nat.add_comm cost d]) }

/-- The facts hold at a later time. The index may have changed. -/
theorem Site.later (site : Site p q lib H P genesis I x fs a c (d + cost) r m)
    (step : Since H [] R d m heap) (same : Frozen (user p) m heap)
    (back : readLE heap (r 4) 8 = readLE m (r 4) 8) (state : FreshState (user p) H (r 2) heap)
    (index : HeaderIndexAt q' H c J heap) (known : J.Has genesis)
    (gap : ∀ s ∈ J.parts c, Apart (wholeOf r) s ∧ Apart (r 2, 72) s ∧
      (r 1 ≠ 0#64 → Apart (r 1, 8) s)) :
    Site p q' lib H P genesis J x fs a c cost r heap :=
  site.after step same (by simp) back state index known gap

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
