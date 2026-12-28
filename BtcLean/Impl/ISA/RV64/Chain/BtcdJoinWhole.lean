import BtcLean.Impl.ISA.RV64.Chain.BlockAnswer
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinEnd
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinNode
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinRefuse
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinSave
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinStart

/-!
  # The parts of btcd's maybeAcceptBlock together

  Checked claims:
  * `leads_joinWhole`: the function from its entry to its return, for a run whose storage is
    known. If the block passes the checks and its chain has more work than the best one, then the
    blocks of this chain must connect.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {ms hs n : List (Word × Nat)} {s : BestStore} {t g w x w₁ w₂ : Word} {W : Word → Word}
  {c : CoinState} {depth k e : Nat} {u : Nat → Word} {B : BtcLean.Block}
  {bs : List BtcLean.Block} {bxs : List Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- The function costs at most this much, if the coin cache has `j` coins behind the call that
saves the block. -/
def joinCost (G : Program) (V : IndexView) (C : CoinView) (B : BtcLean.Block) (n k d : Nat)
    (bs cs : List BtcLean.Block) (j : Nat) : Nat :=
  contextCost G B.txs.val + (G.fee + 2 * C.cost (n + 2 * B.size) + V.total d) +
    (11 * G.fee + (V.total k + V.total d)) + joinRestCost G V C j (B :: bs) cs

/-- The function refuses the block, or the block joins the index. -/
theorem leads_joinWhole (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (math : BigArithmetic G) (hashes : HashLibrary G) (globals : BtcdGlobals G S)
    (type : Constant S btcdRV64StoreClosureTypeBase btcdRV64StoreClosureType)
    (code : BestCode G C H.entry.mem) (code' : BlockContextCode G H.entry.mem)
    (whole : Linked G.p BtcdBlockRV64.image H.entry.mem) (deep : G.deep + 1464 ≤ depth)
    (deep' : C.deep + 952 ≤ depth) (base : H.base = H.entry.mem)
    (run : HoldRun G V C S H ((x + 8#64, 64) :: joinFrame H) n s t (C.after c.chain).headers W c
      depth e (Btcd.RiscV.put u 2 H.sp) H.entry.mem)
    (store : JoinStore G S H x bxs hs ms s.ranges) (grants : Grants G S H ms)
    (old : ∀ r ∈ ms, r ∈ H.old) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (cell : Owned G.p.readable G.p.writable 8 (x + 8#64, 64))
    (state : BlocksAt G V C S H.entry.mem H.b H.i H.v s t c W f T ms k)
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (context : ContextGiven G C S H.b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers
      w₁ w₂ good last)
    (word : readLE H.entry.mem (H.b + 240#64) 8 = w₁)
    (word' : readLE H.entry.mem (H.b + 248#64) 8 = w₂) (block : NewBlock G C S c.stored x bxs B)
    (lends : Lends G C S H.b x B) (caches : List.Forall₂ (Caches G H.entry.mem hs) bxs B.txs.val)
    {j : Nat} (cells : BlockCells G S H.entry.mem hs x B j)
    (shown : Shown G.p.readable 1 (S.data x, 1))
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (few : bs.length + 1 < 2 ^ 27) (few' : c.chain.length < 2 ^ 27)
    (taken : LockAt H.entry.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64) (a₀ : u 10 = H.b)
    (a₁ : u 11 = x) (slow : BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)) &&& 1#64 = 0#64)
    (bound : (readLE S.start (G.thread + 16#64) 8).toNat < (H.sp + 128#64).toNat)
    (top : u 2 = H.sp + 136#64) (entry : u 2 = H.entry.base) (thread : u 27 = G.thread)
    (even : (u 1).toNat % 2 = 0)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : ∀ j ≤ c.count + 2 * B.size, joinCost G V C B c.count k s.dirty.card bs c.chain j ≤ e) :
    Leads G.p G.lib ⟨btcdRV64BlockAcceptBase, u, H.entry.mem⟩
      (Returned G ⟨btcdRV64BlockAcceptBase, u, H.entry.mem⟩ H.entry.writes H.entry.cost
        (BlockAnswer G V C S H.entry.mem H.old H.b H.i H.v x s t c W f T ms k B bs good last)) := by
  have parts := join_parts whole
  have work := code'.work
  have headers := code'.header
  obtain ⟨y, l, eq, -⟩ := after_cons C bs
  have tip : (C.after bs).headers ≠ [] := by
    rw [eq]
    exact List.cons_ne_nil _ _
  have up : T B.header.prevBlockHash ≠ [] := fun none =>
    tip (parent.chain.nil_iff.mp ((state.tree.chain B.header.prevBlockHash).nil_iff.mpr none))
  have same : T B.header.prevBlockHash = (C.after bs).headers := by
    obtain ⟨bs', known, same⟩ := state.tree.known _ (state.tree.stored_head up parent)
    rw [same, parent.unique known]
  have enough := cheap 0 (Nat.zero_le _)
  unfold joinCost at enough
  have box := block.box
  have maps : ∀ r ∈ ms, Fresh G H.entry.mem H.base H.old r ∧ Off G r ∧ Able G S r := fun r mem =>
    ⟨fun x hit => ⟨((grants r mem).2.1 x hit).1, ((grants r mem).2.1 x hit).2.1,
      base ▸ (run.now.held r (List.mem_append_right _ (store.kept r mem)) x hit).live,
      fun _ => ⟨r, old r mem, hit⟩⟩, state.off r mem, (grants r mem).2.1⟩
  have tall : (C.after bs).height = bs.length + 1 := after_length C bs
  refine ((leads_joinStart (back' := u 1) libs.index libs.coins code.index code' parts context block
    lends run store (base ▸ state.nodes) state.own rfl parent.chain tip
    (parent.status 0 (Nat.zero_le _)) caches cells word word' taken
    (by omega) bound top frame spill cell thread rfl even a₀ a₁ rfl slow (by omega)).frozen
      G.keep).bind ?_
  rintro ⟨at_, q, heap⟩ ⟨⟨taken, here⟩, frozen⟩
  dsimp only at taken here frozen
  replace code := code.frozen frozen
  rv_transport frozen
  rcases here with ⟨rfl, bad, back, slot, run⟩ | ⟨rfl, top', thread', error, answer, q', run⟩ |
    ⟨rfl, slots, slot, -, passes, new, run⟩
  · refine (leads_joinRefuse libs.rt libs.index libs.coins code.jumps parts given.types (by omega)
      run frame back even slot box.msg.header.previous taken (by omega)).mono fun o back => ?_
    obtain ⟨at_, top', thread', error, taken, q', run⟩ := back
    exact run.returned at_ (top'.trans top.symm) (thread'.trans thread.symm) entry ⟨taken, .inl
      ⟨error, .inl (state.choice.failed _ bs parent bad), run.stays grants old,
        (base ▸ state).held libs.index run store.kept⟩⟩
  · exact .done (HoldRun.returned (H := { H with kept := ms }) run rfl
      (top'.trans top.symm) (thread'.trans thread.symm) entry ⟨taken,
      .inl ⟨error, .inr answer, run.stays (H := { H with kept := ms })
        (fun r mem => ⟨mem, (grants r mem).2⟩) old, BlocksAt.held (H := { H with kept := ms })
          (base ▸ state) libs.index run fun _ => id⟩⟩)
  · refine ((leads_joinSave (H := { H with kept := ms }) (T := c.count + 2 * B.size) libs given code
      parts type (by omega) (by omega) run slots slot frame spill (base ▸ state.nodes) state.own
      (fun _ => id) state.off (.inr ⟨rfl, rfl, rfl⟩) block.fresh ?_ taken le_rfl
      ?_).frozen G.keep).bind ?_
    · intro some'
      have some' : T B.header.hash ≠ [] := (state.tree.chain _).nil_iff.not.mp some'
      obtain ⟨h, l, -, -, chain⟩ := state.tree.head some'
      exact ⟨state.tree.status _ some', h, l, chain⟩
    · dsimp only
      omega
    rintro ⟨at_, q₁, heap₁⟩ ⟨⟨taken, slots, cs, i, le, here⟩, frozen⟩
    dsimp only at taken slots here frozen
    replace code := code.frozen frozen
    rv_transport frozen
    rcases here with ⟨rfl, none, slot, run⟩ | ⟨rfl, some', node, hs', run⟩
    · have new' : T B.header.hash = [] := (state.tree.chain _).nil_iff.mp none
      refine ((leads_joinNode (H := { H with kept := ms }) (k := k) libs given code whole math
        hashes globals work headers (by omega) run slots slot frame spill (base ▸ state.nodes)
        state.own (fun r mem => ⟨mem, (grants r mem).2⟩) old ?_ (shown_prefix box.shown (by omega)
          rfl) box.own shown box.msg.header (same ▸ parent.chain) ?_ taken
            ?_).frozen G.keep).bind ?_
      · exact fun r mem u at_ => (run.pool.away u at_ r (List.mem_append_right _ mem)).symm
      · rw [same, after_length]
        omega
      · dsimp only
        omega
      rintro ⟨at_, q₂, heap₂⟩ ⟨⟨rfl, taken, slots, a, S', N, A, old', hs, ms', node, next, inputs,
        chain, link, unused, nodes, maps', run⟩, frozen⟩
      dsimp only at taken slots nodes run frozen
      replace code := code.frozen frozen
      rv_transport frozen
      have forest := passes.grown state.tree.heads libs.limit same tip new'
      refine (leads_joinEnd (H := { H with kept := ms }) (d := depth - 288) (k' := k + 1) (c := c)
        (c' := { c with
          blocks := fun y B' n' => c.blocks y B' n' ∨ y = x ∧ B' = B ∧ n' = (C.after bs).height
          stored := Function.update c.stored B.header.hash (some B)
          count := i }) libs given code whole (by omega) (by omega) (by omega) next inputs run
          (.of_new state.tree inputs.more chain link none unused forest) state.tree state.choice
          parent same passes block.fresh nodes state.own maps' slots node rfl state.settled rfl
          (fun _ _ _ => Or.inl) (Or.inr ⟨rfl, rfl, tall.symm⟩) few few'
          (shown_prefix box.shown (by omega) rfl) box.own shown
          box.msg.header.previous slow frame spill lock taken connects ?_ even rfl top entry
          thread le le_rfl).mono fun o back =>
            back.imp fun q heap result => ⟨result.1, .inr result.2⟩
      have := cheap i le
      unfold joinCost at this
      dsimp only
      omega
    · have some' : T B.header.hash ≠ [] := (state.tree.chain _).nil_iff.not.mp some'
      refine (leads_joinEnd (H := { H with kept := ms }) (d := depth - 288) (k' := k) (c := c)
        (c' := { c with
          blocks := fun y B' n' => c.blocks y B' n' ∨ y = x ∧ B' = B ∧ n' = (C.after bs).height
          stored := Function.update c.stored B.header.hash (some B)
          count := i }) libs given code whole (by omega) (by omega) (by omega) .refl .nil run
          (.of_old state.tree some' up block.fresh first) state.tree state.choice parent same passes
          block.fresh
          (base ▸ state.nodes) state.own maps slots node rfl state.settled rfl
          (fun _ _ _ => Or.inl) (Or.inr ⟨rfl, rfl, tall.symm⟩) few few'
          (shown_prefix box.shown (by omega) rfl) box.own shown box.msg.header.previous slow
          frame spill lock taken connects ?_ even rfl top entry
          thread le (Nat.le_succ _)).mono fun o back =>
            back.imp fun q heap result => ⟨result.1, .inr result.2⟩
      have := cheap i le
      unfold joinCost at this
      dsimp only
      omega

end BtcLean.Impl.ISA.RV64.Chain
