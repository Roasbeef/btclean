import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockAccept
import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.RV64.Chain.HoldAccept
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.OrphanState
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven

/-!
  # btcd accepts one block that waited in the orphan pool

  Checked claims:
  * `leads_orphanAccept`: the function maybeAcceptBlock, called by processOrphans. It refuses the
    block, or the block joins the index and the other blocks can still wait.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {F ms os pos : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word} {c : CoinState}
  {depth d e k cost count nodes step : Nat} {g w dd : Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {P : Orphans} {q : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop} {bs : List BtcLean.Block} {o : Orphan} {es : List Orphan}
  {post : State → Prop}

/-- The ranges that maybeAcceptBlock may write besides those of the block. -/
abbrev orphanSlots (sp b : Word) : List (Word × Nat) :=
  [(sp + 8#64, 24), (b + 240#64, 16), (b + 124#64, 24)]

set_option maxRecDepth 65536 in
/-- The function maybeAcceptBlock refuses the block of `o`, or it takes it. -/
theorem leads_orphanAccept
    (h : OrphanState G V C O S H (o.field :: F) s t W c f T ms os k P (o :: es) count nodes depth e
      q m)
    (libs : BestLibs G V C H.b g w) (orphans : OrphanLibrary G O H.b)
    (given : ProcessGiven G V C S H.b H.i H.v dd g w Z times)
    (math : BigArithmetic G) (code : ProcessCode G C O m) (deep : G.deep + 1464 ≤ d)
    (deep' : C.deep + 952 ≤ d) (split : d + 136 ≤ depth)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (sub : Covered (orphanSlots H.sp H.b) (holdRanges H.i H.v F))
    (separate : (holdRanges H.i H.v (o.field :: orphanSlots H.sp H.b)).Pairwise Apart)
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey o.block.header.prevBlockHash)) bs)
    (context : ContextGiven G C S H.b (f (hashKey o.block.header.prevBlockHash))
      (C.after bs).headers 0#64 0#64 (fun _ _ => true) (· = .none))
    (few : bs.length + 1 < 2 ^ 27) (a₀ : q 10 = H.b) (a₁ : q 11 = o.x)
    (slow : BitVec.setWidth 64 (BitVec.setWidth 32 (q 12)) &&& 1#64 = 0#64)
    (link : (q 1).toNat % 2 = 0)
    (cheap : ∀ j ≤ c.count + 2 * o.block.size,
      joinCost G V C o.block c.count k s.dirty.card bs c.chain j ≤ cost)
    (le : cost ≤ e) (gone : P o.block.header.hash = none) (others : ∀ a ∈ es, a.field ∈ F)
    (clear : ∀ a ∈ es, Away a.field (holdRanges H.i H.v (orphanSlots H.sp H.b)))
    (room : chosenCount C (2 * o.block.size) (o.block :: bs) c.chain + o.block.size ≤ step)
    (refused : ∀ q' heap, q' 11 = ruleErrorTable →
      HoldRun G V C S { H with kept := ms ++ (es.flatMap Orphan.cells ++ os), base := heap } F []
        s t (C.after c.chain).headers W c depth (e - cost) q' heap →
      (∀ r ∈ ms ++ (es.flatMap Orphan.cells ++ os), Fresh G H.entry.mem heap H.old r) →
      BlocksAt G V C S heap H.b H.i H.v s t c W f T ms k →
      LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 →
      (∀ r ∈ es.flatMap Orphan.cells ++ os, Same r m heap) →
      Spares F (holdRanges H.i H.v (orphanSlots H.sp H.b)) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (taken : ∀ N H' s' t' c' W' f' T' ms' k' q' heap,
      Extends S (S.keep heap N) →
      H'.b = H.b ∧ H'.i = H.i ∧ H'.v = H.v ∧ H'.sp = H.sp ∧ H'.entry.mem = heap →
      HoldNext G H H'.entry H'.old → BlockPasses C.pow C.params (C.after bs) o.block →
      c'.stored = Function.update c.stored o.block.header.hash (some o.block) →
      (q' 11 = 0#64 ∨ q' 11 = ruleErrorTable ∧ Refuted C (o.block :: bs)) →
      (∀ r ∈ N, Fresh G H.entry.mem heap [] r) →
      (∀ x, G.heap.live H.entry.mem x → G.heap.live heap x) →
      OrphanState G V C O (S.keep heap N) H' F s' t' W' c' f' T' ms' os k' P es (count + step)
        (nodes + 1) depth (e - cost) q' heap →
      Spares F (holdRanges H.i H.v (orphanSlots H.sp H.b)) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockAcceptBase, q, m⟩ post := by
  have run := h.run
  have ready' : OrphanReady G C S m H.b c.stored o := h.ready o (.head _)
  obtain ⟨j, cells⟩ := ready'.fields
  hold_facts
  have split' : (o :: es).flatMap Orphan.cells ++ os =
      o.cells ++ (es.flatMap Orphan.cells ++ os) := by
    rw [List.flatMap_cons, List.append_assoc]
  have member {r : Word × Nat} (mem : r ∈ (boxCells o.txs ++ o.hashes ++ ms) ++
      (es.flatMap Orphan.cells ++ os)) :
      r ∈ ms ++ ((o :: es).flatMap Orphan.cells ++ os) := by
    rw [split']
    simp only [Orphan.cells, List.mem_append] at mem ⊢
    tauto
  have grants : Grants G S H ((boxCells o.txs ++ o.hashes ++ ms) ++
      (es.flatMap Orphan.cells ++ os)) := fun r mem => h.grants r (member mem)
  have origin : ∀ r ∈ (boxCells o.txs ++ o.hashes ++ ms) ++ (es.flatMap Orphan.cells ++ os),
      Fresh G H.entry.mem H.base H.old r := fun r mem => h.base ▸ h.origin r (member mem)
  have mine : ∀ r ∈ o.cells, Away r (es.flatMap Orphan.cells ++ os) := fun r mem u at_ => by
    rcases List.mem_append.mp at_ with at_ | at_
    · obtain ⟨a, mem', other⟩ := List.mem_flatMap.mp at_
      exact ((List.pairwise_cons.mp h.apart).1 a mem').1 r mem u other
    · exact h.far' o (.head _) r mem u at_
  have far : ∀ r ∈ boxCells o.txs ++ o.hashes ++ ms, Away r (es.flatMap Orphan.cells ++ os) :=
    fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact mine r mem
      · exact fun u at_ => h.far r mem u (by rw [split']; exact List.mem_append_right _ at_)
  have away : ∀ r ∈ (boxCells o.txs ++ o.hashes ++ ms) ++ (es.flatMap Orphan.cells ++ os),
      Away r s.ranges := fun r mem u at_ =>
    (run.pool.away u at_ r (List.mem_append_right _ (grants r mem).1)).symm
  have store : BlockStore G o.x o.txs o.hashes ms s.ranges := {
    off := ready'.off
    far := fun r mem u at_ => by
      exact (h.far u at_ r (by rw [split']; exact List.mem_append_left _ mem)).symm
    far' := fun r mem => away r (List.mem_append_left _ (List.mem_append_left _ mem))
    pairs := ready'.pairs
    away := ready'.away }
  have context' : ContextGiven G C S H.b (f (hashKey o.block.header.prevBlockHash))
      (C.after bs).headers (readLE m (H.b + 240#64) 8) (readLE m (H.b + 248#64) 8)
      (fun _ _ => true) (· = .none) :=
    { context with
      checks := checkpoints_none given.points given.pointsOwn given.none context.checks.own }
  have ready : Ready G S q m (joinRanges q H.b H.i H.v o.x)
      (boxCells o.txs ++ o.hashes ++ ms ++ s.ranges) (depth - 136 + 136) cost := by
    have maps := run.toHoldState.grants_pool (ks := []) (ms := (boxCells o.txs ++ o.hashes ++ ms))
      (fun r mem => grants r (List.mem_append_left _ mem)) fun _ _ _ mem => nomatch mem
    have front : Covered (holdRanges H.i H.v (o.field :: F))
        (holdRanges H.i H.v (o.field :: F) ++ H.kept) := fun r mem =>
      ⟨r, List.mem_append_left _ mem, .refl⟩
    have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
    have pool' := ((maps.less fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩).join
      (run.pool.less front)).sub (ks := boxCells o.txs ++ o.hashes ++ ms ++ s.ranges)
        fun r mem => by
          simp only [List.mem_append] at mem ⊢
          tauto
    have inside : Covered (joinRanges q H.b H.i H.v o.x) (holdRanges H.i H.v (o.field :: F)) := by
      rw [joinRanges, top]
      intro r mem
      have wide {a : Word × Nat} (mem : a ∈ holdRanges H.i H.v F) :
          a ∈ holdRanges H.i H.v (o.field :: F) := by
        rcases mem_ranges.mp mem with mem | mem
        · exact mem_ranges.mpr (.inl mem)
        · exact mem_ranges.mpr (.inr (.tail _ mem))
      rcases mem_ranges.mp mem with mem | mem
      · exact ⟨r, mem_ranges.mpr (.inl mem), .refl⟩
      · rcases List.mem_append.mp (show r ∈ orphanSlots H.sp H.b ++ [o.field] from mem) with
          mem | mem
        · obtain ⟨a, one, part⟩ := sub r mem
          exact ⟨a, wide one, part⟩
        · obtain rfl := List.mem_singleton.mp mem
          exact ⟨_, mem_ranges.mpr (.inr (.head _)), .refl⟩
    refine (run.now.less (d := depth) (k' := e) self front self le_rfl le_rfl).ready_pool (qs := [])
      pool' .refl link top run.thread inside inside (fun _ mem => nomatch mem) (by omega) le ?_
    refine separate_of ?_ fun _ _ _ mem => nomatch mem
    change (holdRanges H.i H.v (orphanSlots (q 2) H.b ++ [o.field])).Pairwise Apart
    rw [top]
    have order : (holdRanges H.i H.v (orphanSlots H.sp H.b ++ [o.field])).Perm
        (holdRanges H.i H.v (o.field :: orphanSlots H.sp H.b)) :=
      (((List.perm_append_singleton _ _).cons _).cons _).cons _
    exact separate.perm order.symm fun h => h.symm
  have call := leads_blockAccept (w₁ := readLE m (H.b + 240#64) 8)
    (w₂ := readLE m (H.b + 248#64) 8) libs given.best math given.sanity.hashes
    given.sanity.globals given.save code.best code.context code.block (by omega) (by omega) ready
    (fun r mem => (List.mem_append.mp mem).elim (fun mem => (grants r
      (List.mem_append_left _ mem)).2.1) (run.pool.able r)) (by rw [top]; exact spill) lock
    cells.own run.off h.blocks parent context' rfl rfl ready'.block
    (ready'.lends S ⟨fun _ => id, fun _ _ => rfl⟩) store ready'.caches cells
    ready'.shown (h.headers o (.head _)) few h.short h.taken a₀ a₁ slow cheap
  have slots : Covered (holdRanges H.i H.v (orphanSlots (q 2) H.b))
      (holdRanges H.i H.v F) := fun r mem => by
    rcases mem_ranges.mp mem with mem | mem
    · exact ⟨r, mem_ranges.mpr (.inl mem), .refl⟩
    · exact sub r (by rwa [top] at mem)
  refine run.accept (rs := holdRanges H.i H.v (orphanSlots (q 2) H.b))
    (ws := boxCells o.txs ++ o.hashes ++ ms)
    (os := es.flatMap Orphan.cells ++ os) (ms := ms) grants (h.fields o (.head _)).2 origin far
    away call slots le ?_ ?_
  · intro q' heap error _ lock state run' fresh bytes spares frozen
    rw [top] at spares
    exact refused q' heap error run' fresh state lock bytes spares frozen
  · intro N s' t' c' W' f' T' ms' k' q' heap one lock run' grants' next far'' bytes spares
      frozen live
    rw [top] at spares
    have hashes : ∀ a ∈ es, a.block.header.hash ≠ o.block.header.hash := fun a mem =>
      (((List.pairwise_cons.mp h.apart).1 a mem).2).symm
    have old : ∀ a ∈ es, a.field ∈ H.old := fun a mem => (h.fields a (.tail _ mem)).2
    have next' := next.older (gs := es.map Orphan.field) fun r mem x hit => by
      obtain ⟨a, mem', rfl⟩ := List.mem_map.mp mem
      have at_ : a.field ∈ holdRanges H.i H.v F := mem_ranges.mpr (.inr (others a mem'))
      exact ⟨(run'.now.able a.field at_ x hit).1, (run'.now.able a.field at_ x hit).2.1,
        (run'.now.held a.field (List.mem_append_left _ at_) x hit).live,
        fun _ => ⟨_, old a mem', hit⟩⟩
    have inputs : Extends S (S.keep heap N) := one.inputs
    refine taken N { H.rest heap (e - cost) F (ms' ++ (es.flatMap Orphan.cells ++ os)) s'.ranges
        with old := es.map Orphan.field ++
          (H.rest heap (e - cost) F (ms' ++ (es.flatMap Orphan.cells ++ os)) s'.ranges).old }
      s' t' c' W' f' T' ms' k' q' heap inputs ⟨rfl, rfl, rfl, rfl, rfl⟩ next' one.passes one.stored
      one.answer (fun r mem => run.now.newer (one.news r mem)) live ?_ spares frozen
    refine
      { run := run'.older _
        base := rfl
        blocks := one.state
        grants := grants'
        origin := fun r mem x hit => ?_
        pool := orphans.extend (orphans.same h.pool fun r mem =>
          bytes r (List.mem_append_right _ mem)) inputs
        listed := fun K x B some => ?_
        ready := fun a mem => (h.ready a (.tail _ mem)).more inputs ?_ ?_ ?_
        far := far''
        far' := fun a mem => h.far' a (.tail _ mem)
        apart := (List.pairwise_cons.mp h.apart).2
        fields := fun a mem => ⟨others a mem, List.mem_append_left _ (List.mem_map_of_mem mem)⟩
        headers := fun a mem x l eq => h.headers a (.tail _ mem) x l
          (one.heads _ (hashes a mem) ▸ eq)
        coins := ?_
        size := by
          have := one.nodes
          have := h.size
          omega
        clean := one.clean
        short := ?_
        taken := lock }
    · have kept := (grants' r mem).1
      exact ⟨((grants' r mem).2.1 x hit).1, ((grants' r mem).2.1 x hit).2.1,
        (run'.now.held r (List.mem_append_right _ kept) x hit).live,
        fun _ => ⟨r, List.mem_append_right _ (List.mem_append_left _ mem), hit⟩⟩
    · obtain ⟨a, mem, rfl, rfl, rfl⟩ := h.listed K x B some
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [gone] at some
        cases some
      · exact ⟨a, mem, rfl, rfl, rfl⟩
    · rw [one.stored, Function.update_of_ne (hashes a mem)]
      exact (h.ready a (.tail _ mem)).block.fresh
    · exact fun x hit => spares a.field (others a mem) x hit
        (outside_iff.mpr fun u at_ other => clear a mem u at_ x hit other)
    · exact fun r mem' => bytes r (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨a, mem, mem'⟩))
    · have := one.count
      have := h.coins
      unfold chosenCount at *
      omega
    · rcases one.chain with eq | eq
      · rw [eq]
        exact h.short
      · rw [eq]
        exact few

end BtcLean.Impl.ISA.RV64.Chain
