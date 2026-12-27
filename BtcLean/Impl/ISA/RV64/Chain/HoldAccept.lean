import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.RV64.Chain.HoldFound
import BtcLean.Impl.ISA.RV64.Chain.HoldSwap

/-!
  # A call of btcd's maybeAcceptBlock in a function that owns the best chain

  Checked claims:
  * `HoldRun.accept`: the function goes on. If the block has joined the index, then the rest of
    the function has the new storage and more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs ws os ms : List (Word × Nat)} {s : BestStore} {t x pc : Word} {W : Word → Word}
  {c : CoinState} {depth e k j : Nat} {q : Nat → Word} {m : Memory} {B : BtcLean.Block}
  {bs : List BtcLean.Block} {g : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {z : Word × Nat} {post : State → Prop}

/-- The function gives the storage `ws`, the fields `z` of the block and the storage of the best
chain away. It keeps the storage `os`. -/
theorem HoldRun.accept
    (run : HoldRun G V C S H (z :: f) n s t (C.after c.chain).headers W c depth e q m)
    (grants : Grants G S H (ws ++ os)) (old : z ∈ H.old)
    (first : ∀ r ∈ ws ++ os, Fresh G H.entry.mem H.base H.old r)
    (far : ∀ r ∈ ws, Away r os) (far' : ∀ r ∈ ws ++ os, Away r s.ranges)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ (z :: (ws ++ s.ranges))) k
      (BlockAnswer G V C S m (z :: (ws ++ s.ranges)) H.b H.i H.v x s t c W g T ms j B bs good
        last)))
    (sub : Covered rs (holdRanges H.i H.v f)) (cheap : k ≤ e)
    (refused : ∀ q' heap, q' 11 = ruleErrorTable →
      (Refuted C bs ∨ ContextAnswer C (C.after bs) B good last ruleErrorTable) →
      LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 →
      BlocksAt G V C S heap H.b H.i H.v s t c W g T ms j →
      HoldRun G V C S { H with kept := ms ++ os, base := heap } f n s t
        (C.after c.chain).headers W c depth (e - k) q' heap →
      (∀ r ∈ ms ++ os, Fresh G H.entry.mem heap H.old r) →
      (∀ r ∈ os, Same r m heap) → Spares f rs m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (taken : ∀ N s' t' c' W' g' T' ms' j' q' heap,
      BlockTaken G V C S m (z :: (ws ++ s.ranges)) H.b H.i H.v x c j T B bs N s' t' c' W' g' T' ms'
        j' q' heap →
      LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 →
      HoldRun G V C (S.keep heap N) (H.rest heap (e - k) f (ms' ++ os) s'.ranges) f [] s' t'
        (C.after c'.chain).headers W' c' depth (e - k) q' heap →
      Grants G (S.keep heap N) (H.rest heap (e - k) f (ms' ++ os) s'.ranges) (ms' ++ os) →
      HoldNext G H (H.rest heap (e - k) f (ms' ++ os) s'.ranges).entry
        ((ms' ++ os) ++ s'.ranges) →
      (∀ r ∈ ms', Away r os) → (∀ r ∈ os, Same r m heap) → Spares f rs m heap → Frozen G.p m heap →
      (∀ x, G.heap.live H.entry.mem x → G.heap.live heap x) →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have mine := run.toHoldState
  obtain ⟨run, cell, away⟩ := run.release
  have front : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) := fun r mem =>
    ⟨r, List.mem_append_left _ mem, .refl⟩
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have maps := (run.toHoldState.grants_pool (ks := []) grants fun _ _ _ mem => nomatch mem).less
    (qs := holdRanges H.i H.v f) fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have cell' := cell.less front
  have given := (cell'.join (maps.join (run.pool.less front))).sub (ks := z :: (ws ++ s.ranges))
    fun r mem => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto
  have beside : ∀ r ∈ z :: (ws ++ s.ranges), Away r os := List.forall_mem_cons.mpr
    ⟨fun u at_ => cell.away _ (.head _) u (List.mem_append_right _
      (grants u (List.mem_append_right _ at_)).1), fun r mem => (List.mem_append.mp mem).elim
        (far r) fun mem u at_ => (far' u (List.mem_append_right _ at_) r mem).symm⟩
  have stays : ∀ r ∈ (ws ++ os) ++ s.ranges, Fresh G H.entry.mem m H.old r := fun r mem =>
    (List.mem_append.mp mem).elim (run.origin grants first r) (run.fresh r)
  have start : ∀ r ∈ z :: (ws ++ s.ranges), Fresh G H.entry.mem m H.old r :=
    List.forall_mem_cons.mpr ⟨fun y hit => ⟨(cell.able _ (.head _) y hit).1,
      (cell.able _ (.head _) y hit).2.1, (cell.held _ (.head _) y hit).live,
        fun _ => ⟨z, old, hit⟩⟩, fun r mem => stays r (by
          simp only [List.mem_append] at mem ⊢
          tauto)⟩
  have now := run.now.less (d := depth) (k' := e) self front self le_rfl le_rfl
  refine leads_renew now given (maps.sub fun r mem => List.mem_append_right _ mem) beside call .refl
    run.top run.thread sub sub self cheap fun q' heap top thread _ now _ spares
      ⟨renew, others, bytes, lock, answer⟩ frozen => ?_
  have own : ∀ r ∈ os, Fresh G H.entry.mem heap H.old r := fun r mem =>
    Fresh.later (stays r (List.mem_append_left _ (List.mem_append_right _ mem)))
      (others.held r mem) .refl
  have spares' : Spares f rs m heap := fun r mem => spares r (mem_ranges.mpr (.inr mem))
  rcases answer with ⟨error, reason, fresh, state⟩ | ⟨N, s', t', c', W', g', T', ms', j', taken'⟩
  · obtain ⟨pool, near, -⟩ := renew (ms ++ s.ranges) fresh
    have maps' : Pool G S H.entry H.sp (holdRanges H.i H.v f) ((ms ++ os) ++ s.ranges) heap :=
      (pool.join others).sub fun r mem => by
        simp only [List.mem_append] at mem ⊢
        tauto
    refine refused q' heap error reason lock state ⟨⟨?_, ?_, ?_, run.site, run.off, run.apart,
      ?_, fun _ _ _ _ => rfl, top, thread, state.index⟩, state.coins⟩
      (fun r mem => (List.mem_append.mp mem).elim (fun mem =>
        (fresh r (List.mem_append_left _ mem)).chain start run.now.live) (own r)) bytes spares'
      frozen
    · refine { now with held := fun r mem => ?_ }
      exact (List.mem_append.mp mem).elim (now.held r) fun mem =>
        maps'.held r (List.mem_append_left _ mem)
    · have own := maps'.sub (ks := s.ranges) fun r mem => List.mem_append_right _ mem
      refine { own with away := fun r mem u at_ => ?_ }
      rcases List.mem_append.mp at_ with at_ | at_
      · exact own.away r mem u at_
      · rcases List.mem_append.mp at_ with at_ | at_
        · exact (state.far u at_ r mem).symm
        · exact (far' u (List.mem_append_right _ at_) r mem).symm
    · exact fun r mem => Fresh.later (run.fresh r mem)
        (maps'.held r (List.mem_append_right _ mem)) .refl
    · exact fun r mem => maps'.away r (List.mem_append_left _ mem)
  · obtain ⟨pool, near, new⟩ := renew (N ++ (ms' ++ s'.ranges)) fun r mem =>
      (List.mem_append.mp mem).elim (fun mem => (taken'.news r mem).more (List.nil_subset _))
        (taken'.fresh r)
    have maps' : Pool G S H.entry H.sp (holdRanges H.i H.v f) ((ms' ++ os) ++ s'.ranges) heap :=
      (pool.join others).sub fun r mem => by
        simp only [List.mem_append] at mem ⊢
        tauto
    have beyond : ∀ r ∈ os, Away r (N ++ (ms' ++ s'.ranges)) := fun r mem u at_ =>
      (near u at_ r mem).symm
    have state := taken'.state
    have far₁ : ∀ r ∈ (ms' ++ os) ++ s'.ranges, Away r N := fun r mem => by
      simp only [List.mem_append] at mem
      rcases mem with (mem | mem) | mem
      · exact taken'.away r (List.mem_append_left _ mem)
      · exact fun u at_ => beyond r mem u (List.mem_append_left _ at_)
      · exact taken'.away r (List.mem_append_right _ mem)
    have cross : ∀ r ∈ ms' ++ os, Away r s'.ranges := fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact state.far r mem
      · exact fun u at_ => beyond r mem u (List.mem_append_right _ (List.mem_append_right _ at_))
    have offs : ∀ r ∈ ms' ++ os, Off G r := fun r mem =>
      (List.mem_append.mp mem).elim (state.off r)
        fun mem => (grants r (List.mem_append_right _ mem)).2.2.1
    have origin : ∀ r ∈ (ms' ++ os) ++ s'.ranges, Fresh G H.entry.mem heap H.old r :=
      fun r mem => by
        simp only [List.mem_append] at mem
        rcases mem with (mem | mem) | mem
        · exact (taken'.fresh r (List.mem_append_left _ mem)).chain start run.now.live
        · exact own r mem
        · exact (taken'.fresh r (List.mem_append_right _ mem)).chain start run.now.live
    obtain ⟨run', grants', next⟩ := Now.hold (H := H) (q := q') now maps' self
      (fun r mem => (run.now.newer (taken'.news r mem)).lasting run.now.first
        fun _ mem => (nomatch mem)) (fun r mem u at_ =>
          (pool.away u (List.mem_append_left _ at_) r mem).symm) far₁ cross offs origin run.site
      run.off run.apart top thread state.index state.coins
    exact taken N s' t' c' W' g' T' ms' j' q' heap taken' lock run' grants' next
      (fun r mem => near r (List.mem_append_right _ (List.mem_append_left _ mem))) bytes spares'
      frozen now.live

end BtcLean.Impl.ISA.RV64.Chain
