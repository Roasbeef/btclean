import BtcLean.Impl.ISA.RV64.Chain.BlockMarks
import BtcLean.Impl.ISA.RV64.Chain.BlockNodes
import BtcLean.Impl.ISA.RV64.Chain.BlockTaken
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinRest
import BtcLean.Impl.ISA.RV64.Chain.Go.NewInputs
import BtcLean.Impl.ISA.RV64.Chain.HoldNext

/-!
  # The return of btcd's maybeAcceptBlock for a new block

  Checked claims:
  * `leads_joinEnd`: from the entry of the block in the index to the return. The blocks must
    connect if the new chain has more work than the best one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S S' : Given} {H : HoldSite}
  {A : Activation} {n old ms' N : List (Word × Nat)} {s s' : BestStore}
  {pc t a g w x back' z : Word}
  {W W' : Word → Word} {c c' : CoinState} {depth d e k k' : Nat}
  {u q : Nat → Word} {m base : Memory}
  {B : BtcLean.Block} {bs : List BtcLean.Block} {f f' : List (BitVec 8) → Word}
  {T T' : Hash256 → List BlockHeader}

/-- The function returns, and the block belongs to the index. -/
theorem leads_joinEnd (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (code : BestCode G C m) (parts : Linked G.p BtcdBlockRV64.image m) (deep : G.deep + 1176 ≤ d)
    (deep' : C.deep + 664 ≤ d) (split : d + 288 ≤ depth)
    (next : HoldNext G H A old) (inputs : NewInputs G H.entry.mem S S' N)
    (run : HoldRun G V C S' ⟨A, old, ms', base, H.b, H.i, H.v, H.sp⟩ (joinFrame H) n s' t
      (C.after c'.chain).headers W' c' depth e q m)
    (joins : BlockJoins G S S' s.status s'.status (headerParams C.pow C.params) f f' T T' W W'
      B.header a)
    (tree : NodeTree G C S s.status c.stored f T W)
    (choice : ChainChoice G C S s.status c.stored (f (hashKey (firstHash C))) W 0#64 t c.chain)
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (same : T B.header.prevBlockHash = (C.after bs).headers)
    (passes : BlockPasses C.pow C.params (C.after bs) B) (new : c.stored B.header.hash = none)
    (nodes : V.nodes base (S.data (H.i + 48#64)) ms' f' k') (own : Within S.I (H.i + 48#64, 8))
    (maps : ∀ r ∈ ms', Fresh G A.mem base old r ∧ Off G r ∧ Able G S' r)
    (slots : JoinSlots H.sp back' H.b x z m) (node : q 5 = a)
    (chain : c'.chain = c.chain) (settled : c'.ahead = none)
    (stored : c'.stored = Function.update c.stored B.header.hash (some B))
    (blocks : ∀ y B' n, c.blocks y B' n → c'.blocks y B' n) (block : c'.blocks x B (bs.length + 1))
    (few : bs.length + 1 < 2 ^ 27) (few' : c.chain.length < 2 ^ 27)
    (shown : Shown G.p.readable 8 (x, 8)) (ownBlock : Within S.I (x, 8))
    (shown' : Shown G.p.readable 1 (S.data x, 1))
    (previous : Text G S (S.data x + 4#64) B.header.prevBlockHash.bytes) (slow : z &&& 1#64 = 0#64)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : joinRestCost G V C c'.count (B :: bs) c.chain ≤ e) (even : back'.toNat % 2 = 0)
    (link : u 1 = back') (top : u 2 = H.sp + 136#64) (entry : u 2 = H.entry.base)
    (thread : u 27 = G.thread) (loaded : c'.count ≤ c.count + 2 * B.size) (size : k' ≤ k + 1) :
    Leads G.p G.lib ⟨0x2dc0ea#64, q, m⟩ (Returned G ⟨pc, u, H.entry.mem⟩ H.entry.writes H.entry.cost
      fun q heap => LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧
        ∃ N s' t' c' W' f' T' ms' k', BlockTaken G V C S H.entry.mem H.old H.b H.i H.v x c k T B
          bs N s' t' c' W' f' T' ms' k' q heap) := by
  have more := inputs.more
  have data : S'.data x = S.data x := more.read ownBlock
  have grown := joins.known tree new parent same passes
  have choice' := joins.choice tree new choice
  have rules := joins.rules tree new parent same passes
  rw [← stored] at grown choice' rules
  rw [← chain] at choice' few' cheap
  have most : chosenCount C c'.count (B :: bs) c.chain ≤
      chosenCount C (c.count + 2 * B.size) (B :: bs) c.chain := by
    unfold chosenCount
    omega
  refine (leads_joinRest (H := ⟨A, old, ms', base, H.b, H.i, H.v, H.sp⟩) libs
    (given.more more) code parts deep deep' split run slots even frame spill
    node choice' grown settled block few few' shown (more.within ownBlock) (data ▸ shown')
    (data ▸ more.text previous) slow lock taken
    (chain ▸ connects) cheap).mono fun o back => ?_
  obtain ⟨here, top', thread', taken, s₂, t₂, W₂, c₂, q₂, run, out, clean, few₂⟩ := back
  have still := run.now.world.still
  have last := inputs.last still
  have pool := run.pool
  have fresh : ∀ r ∈ ms' ++ s₂.ranges, Fresh G A.mem o.mem old r := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (maps r mem).1.last (run.now.held r (List.mem_append_right _ mem))
    · exact run.fresh r mem
  refine next.ends pc u _ o entry ⟨here.trans link.symm, top'.trans top.symm,
    thread'.trans thread.symm, run.now.live, ?_, run.now.world.tidy, ?_, taken, N, s₂, t₂, c₂, W₂,
    f', T', ms', k', inputs.fresh run.now.world, fun r mem => ?_, fun r mem => next.fresh r _
      (fresh r mem), more.trans last, BlocksAt.lift ⟨run.index, run.coins, out.settled,
        more.within own, ?_, fun r mem => (maps r mem).2.1, fun r mem u at_ => (pool.away u at_ r
          (List.mem_append_right _ mem)).symm, ?_, ?_⟩ libs.coins last, passes, ?_, ?_, joins.heads,
      fun y B' n one => out.blocks y B' n (blocks y B' n one), out.blocks _ _ _ block,
      chain ▸ out.chain, out.answer, by
        rw [← chain] at most ⊢
        omega, size, clean⟩
  · exact run.now.room
  · have := run.now.kept
    dsimp only at this ⊢
    rwa [entry, ← next.base]
  · refine inputs.away ((List.mem_append.mp mem).elim (fun mem => (maps r mem).2.2) (pool.able r))
  · rw [show S'.data (H.i + 48#64) = S.data (H.i + 48#64) from more.read own]
    exact libs.index.nodes_same nodes run.quiet
  · rw [out.status, out.stored]
    exact rules.marked grown out.marked
  · rw [out.status, out.stored]
    exact out.choice
  · exact out.stored.trans stored
  · rw [joins.head, same]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
