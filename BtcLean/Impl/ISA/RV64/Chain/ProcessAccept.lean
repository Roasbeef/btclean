import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockAccept
import BtcLean.Impl.ISA.RV64.Chain.HoldAccept
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock calls maybeAcceptBlock

  Checked claims:
  * `ProcessState.ready_accept`: the callee can start.
  * `ProcessState.accept`: the function goes on. If the block has joined the index, then the rest
    of the function has the new storage and more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word} {c : CoinState}
  {depth d e k cost : Nat} {back x fl p g w w₁ w₂ dd : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop} {bs : List BtcLean.Block}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {post : State → Prop}

/-- The function maybeAcceptBlock may write the storage of the block, of the index and of the
best chain. -/
theorem ProcessState.ready_accept
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (link : (q 1).toNat % 2 = 0) (deep : d ≤ depth) (cheap : cost ≤ e) :
    Ready G S q m (joinRanges q H.b H.i H.v x) (boxCells bxs ++ hs ++ ms ++ s.ranges) d cost := by
  obtain ⟨main, rfl, blocks, store, caches, pool, code⟩ := h
  have run := main.run
  have maps := run.toHoldState.grants_pool (ks := []) store.grants fun _ _ _ mem => nomatch mem
  hold_facts
  have sub : Covered (joinRanges q H.b H.i H.v x)
      (holdRanges H.i H.v ((x + 8#64, 64) :: processFrame H)) := by
    rw [joinRanges, top]
    region
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have front : Covered (holdRanges H.i H.v ((x + 8#64, 64) :: processFrame H))
      (holdRanges H.i H.v ((x + 8#64, 64) :: processFrame H) ++ H.kept) := fun r mem =>
    ⟨r, List.mem_append_left _ mem, .refl⟩
  have pool' := ((maps.less fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩).join
    (run.pool.less front)).sub (ks := boxCells bxs ++ hs ++ ms ++ s.ranges) fun r mem => by
      simp only [List.mem_append] at mem ⊢
      tauto
  refine (run.now.less (d := depth) (k' := e) self front self le_rfl le_rfl).ready_pool (qs := [])
    pool' .refl link top run.thread sub sub (fun _ mem => nomatch mem) deep cheap ?_
  rw [joinRanges, top]
  delta holdRanges
  go_separate

set_option maxRecDepth 65536 in
/-- The function maybeAcceptBlock refuses the block, or the block joins the index. -/
theorem ProcessState.accept
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w) (given : ProcessGiven G V C S H.b H.i H.v dd g w Z times)
    (math : BigArithmetic G) (deep : G.deep + 1600 ≤ depth) (deep' : C.deep + 1088 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (context : ContextGiven G C S H.b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers
      0#64 0#64 (fun _ _ => true) (· = .none))
    (block : NewBlock G C S c.stored x bxs B) (lends : Lends G C S H.b x B)
    (shown : Shown G.p.readable 1 (S.data x, 1))
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (few : bs.length + 1 < 2 ^ 27) (few' : c.chain.length < 2 ^ 27) (a₀ : q 10 = H.b)
    (a₁ : q 11 = x) (slow : BitVec.setWidth 64 (BitVec.setWidth 32 (q 12)) &&& 1#64 = 0#64)
    (link : (q 1).toNat % 2 = 0)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : ∀ j ≤ c.count + 2 * B.size,
      joinCost G V C B c.count k s.dirty.card bs c.chain j ≤ cost) (le : cost ≤ e)
    (refused : ∀ q' heap, q' 11 = ruleErrorTable →
      (Refuted C bs ∨ ContextAnswer C (C.after bs) B (fun _ _ => true) (· = .none)
        ruleErrorTable) →
      ProcessStop G V C O S { H with kept := ms ++ os, base := heap } s t W c depth 0 back x fl ms
        os f T k P q' heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (taken : ∀ N s' t' c' W' f' T' ms' k' q' heap,
      BlockTaken G V C S m ((x + 8#64, 64) :: ((boxCells bxs ++ hs ++ ms) ++ s.ranges)) H.b H.i H.v
        x c k T B bs N s' t' c' W' f' T' ms' k' q' heap →
      HoldNext G H (H.rest heap (e - cost) (processFrame H) (ms' ++ os) s'.ranges).entry
        ((ms' ++ os) ++ s'.ranges) → readLE heap (H.sp + 136#64) 8 = p →
      ProcessStop G V C O (S.keep heap N)
        (H.rest heap (e - cost) (processFrame H) (ms' ++ os) s'.ranges) s' t' W' c' depth
        (e - cost) back x fl ms' os f' T' k' P q' heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockAcceptBase, q, m⟩ post := by
  have ready := h.ready_accept (d := depth - 136 + 136) (cost := cost) link (by omega) le
  obtain ⟨main, rfl, blocks, store, caches, pool, code⟩ := h
  have run := main.run
  hold_facts
  have join {r : Word × Nat} (mem : r ∈ (boxCells bxs ++ hs ++ ms) ++ os) :
      r ∈ boxCells bxs ++ (hs ++ (ms ++ os)) := by
    simp only [List.mem_append] at mem ⊢
    tauto
  have far : ∀ r ∈ (boxCells bxs ++ hs ++ ms) ++ os, Away r s.ranges := fun r mem u at_ =>
    (run.pool.away u at_ r (List.mem_append_right _ (store.grants r (join mem)).1)).symm
  have store' : BlockStore G x bxs hs ms s.ranges := {
    off := List.forall_mem_cons.mpr ⟨store.off, fun r mem => (store.grants r (by
      simp only [List.mem_append] at mem ⊢
      tauto)).2.2.1⟩
    far := fun r mem u at_ => (List.mem_append.mp mem).elim (fun mem => store.away r mem u (by
      simp only [List.mem_append]
      tauto)) fun mem => store.far r mem u (List.mem_append_left _ at_)
    far' := fun r mem => far r (List.mem_append_left _ (List.mem_append_left _ mem))
    pairs := store.pairs
    away := fun r mem u at_ => store.away r mem u (List.mem_append_left _ at_) }
  have context' : ContextGiven G C S H.b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers
      (readLE H.base (H.b + 240#64) 8) (readLE H.base (H.b + 248#64) 8) (fun _ _ => true)
      (· = .none) :=
    { context with
      checks := checkpoints_none given.points given.pointsOwn given.none context.checks.own }
  have call := leads_blockAccept (w₁ := readLE H.base (H.b + 240#64) 8)
    (w₂ := readLE H.base (H.b + 248#64) 8) libs.best given.best math given.sanity.hashes
    given.sanity.globals given.save code.best code.context code.block (by omega) (by omega) ready
    (fun r mem => (List.mem_append.mp mem).elim (fun mem => (store.grants r (join
      (List.mem_append_left _ mem))).2.1) (run.pool.able r)) (by rw [top]; region) lock
    main.cells.own run.off blocks parent
    context' rfl rfl block lends store' caches (main.cells.same (fun _ _ => rfl)
      main.cells.height (List.nil_subset _) fun _ mem => nomatch mem) shown first few few'
    main.taken a₀ a₁ slow connects cheap
  refine run.accept (rs := holdRanges H.i H.v [(q 2 + 8#64, 24), (H.b + 240#64, 16),
    (H.b + 124#64, 24)]) (ws := boxCells bxs ++ hs ++ ms) (os := os) (ms := ms)
    (fun r mem => store.grants r (join mem)) store.old
    (fun r mem => store.first r (join mem)) ?_ far call (by rw [top]; region) le ?_ ?_
  · intro r mem u at_
    rcases List.mem_append.mp mem with mem | mem
    · exact (List.mem_append.mp mem).elim (fun mem => store.away r mem u (List.mem_append_right _
        (List.mem_append_right _ at_))) fun mem => store.far r mem u (List.mem_append_right _ at_)
    · exact store.apart r mem u at_
  · intro q' heap error reason lock state run' fresh bytes spares frozen
    rw [top] at spares
    refine refused q' heap error reason ⟨run'.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
      (Nat.zero_le _), main.slots.same ?_ ?_ ?_ ?_ ?_, lock, state, fun r mem => ⟨mem, ?_⟩, fresh,
      store.apart, libs.orphans.same pool bytes, code.frozen frozen⟩
    any_goals region
    exact (store.grants r (List.mem_append_right _ (List.mem_append_right _ mem))).2
  · intro N s' t' c' W' f' T' ms' k' q' heap taken' lock run' grants next apart' bytes spares
      frozen _
    rw [top] at spares
    refine taken N s' t' c' W' f' T' ms' k' q' heap taken' next ?_ ⟨run', main.slots.same ?_ ?_ ?_
      ?_ ?_, lock, taken'.state, grants, fun r mem y hit => ⟨((grants r mem).2.1 y hit).1,
        ((grants r mem).2.1 y hit).2.1, (run'.now.held r (List.mem_append_right _ mem) y hit).live,
        fun _ => ⟨r, List.mem_append_left _ mem, hit⟩⟩, apart',
      libs.orphans.extend (libs.orphans.same pool bytes) taken'.inputs, code.frozen frozen⟩
    any_goals region
    exact Eq.trans (Same.read (by region) .refl) main.place

end BtcLean.Impl.ISA.RV64.Chain
