import BtcLean.Impl.ISA.RV64.Chain.OrphanLoop
import BtcLean.Impl.ISA.RV64.Chain.OrphanStep

/-!
  # Steps inside the loop of btcd's processOrphans

  Checked claims:
  * `OrphanLoop.step`: a step that writes only the arguments and the local variables keeps the
    invariant.
  * `OrphanLoop.drop`: a hash for which no block waits is done.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- A call that writes parts of the ranges `ws` spares what is outside them. -/
theorem spares_wider {l rs ws : List (Word × Nat)} {m heap : Memory} (h : Spares l rs m heap)
    (sub : Covered rs ws) : Spares l ws m heap := fun r mem x hit out =>
  h r mem x hit (outside_iff.mpr fun u at_ other => by
    obtain ⟨w, one, part⟩ := sub u at_
    exact outside_iff.mp out w one (part x other))

/-- The ranges that no step of the loop writes, apart from the areas for arguments and local
variables. -/
theorem orphan_quiet {sp b : Word} {rest : List (Word × Nat)}
    (apart : (orphanFrame sp b ++ rest).Pairwise Apart) :
    ∀ r ∈ (sp, 8) :: (sp + 144#64, 80) :: (sp + 232#64, 24) :: (b + 240#64, 16) ::
      (b + 124#64, 24) :: rest, Away r [(sp + 8#64, 40), (sp + 48#64, 96)] := by
  obtain ⟨frame, -, cross⟩ := List.pairwise_append.mp apart
  simp only [orphanFrame, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at frame
  obtain ⟨⟨c₀, c₁, -⟩, ⟨-, d₁, d₂, d₃, d₄⟩, ⟨e₀, e₁, e₂, e₃⟩, -⟩ := frame
  intro r mem u at_
  have one : (sp + 8#64, 40) ∈ orphanFrame sp b := .tail _ (.head _)
  have two : (sp + 48#64, 96) ∈ orphanFrame sp b := .tail _ (.tail _ (.head _))
  simp only [List.mem_cons] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases mem with rfl | rfl | rfl | rfl | rfl | mem <;> rcases at_ with rfl | rfl
  exacts [c₀, c₁, d₁.symm, e₀.symm, d₂.symm, e₁.symm, d₃.symm, e₂.symm, d₄.symm, e₃.symm,
    (cross _ one r mem).symm, (cross _ two r mem).symm]

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {A ms os : List (Word × Nat)} {s : BestStore} {t p : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k count nodes e e' cap : Nat} {P : Orphans}
  {es : List Orphan} {Ks pending : List Hash256} {K : Hash256} {q q' : Nat → Word}
  {m heap : Memory}

/-- A step that writes only the arguments and the local variables keeps the invariant. The
function still owns the best chain at the new memory. The step can store first and then call a
function. -/
theorem OrphanLoop.step
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks pending q m)
    (lib : IndexLibrary G V) (orphans : OrphanLibrary G O E.site.b)
    (run : HoldRun G V C S H (orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field)) [] s t
      (C.after c.chain).headers W c E.depth e' q' heap)
    {m' : Memory} (stores : Changes [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)] m m')
    (spares : Spares (orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field))
      [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)] m' heap)
    (codes : ProcessCode G C O heap) (cost : es.length * E.unit G O ≤ e') :
    OrphanLoop G V C O E S { H with base := heap } A s t W c f T ms os k P es count nodes e' p cap
      Ks pending q' heap := by
  have apart := h.state.run.apart.tail.tail.tail
  have quiet := orphan_quiet apart
  have same {r u : Word × Nat} (mem : u ∈ orphanFrame E.site.sp E.site.b ++
      (A ++ es.map Orphan.field)) (part : Part r u)
      (away : Away r [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)]) : Same r m heap :=
    same_spares (same_changes same_refl stores away) spares part mem away
  have fields : ∀ o ∈ es, Same o.field m heap := fun o mem => by
    have at_ : o.field ∈ A ++ es.map Orphan.field :=
      List.mem_append_right _ (List.mem_map_of_mem mem)
    exact same (List.mem_append_right _ at_) .refl
      (quiet _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ at_))))))
  have lock : Same (E.site.b + 124#64, 24) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _)))))))) .refl (quiet _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have link : Same (E.site.sp, 8) m heap :=
    same (List.mem_append_left _ (.head _)) .refl (quiet _ (.head _))
  have args : Same (E.site.sp + 232#64, 24) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) .refl
      (quiet _ (.tail _ (.tail _ (.head _))))
  have queue : Same (p, 8 * cap) m heap := by
    obtain ⟨u, mem, part⟩ := h.array
    rcases List.mem_cons.mp mem with rfl | mem
    · exact same (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))) part
        (fun u at_ => (quiet _ (.tail _ (.head _)) u at_).mono part)
    · have at_ : u ∈ A ++ es.map Orphan.field := List.mem_append_left _ mem
      exact same (List.mem_append_right _ at_) part
        (fun w one =>
          (quiet _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ at_))))) w one).mono part)
  have state := h.state.step lib (h.site.1.symm ▸ orphans) run fields (h.site.1.symm ▸ lock)
  exact
    { state := state
      site := h.site
      next := h.next
      alive := h.alive
      news := h.news
      code := codes
      queue := h.queue.same queue
      array := h.array
      link := (link.read .refl).trans h.link
      chain := (args.read (by region)).trans h.chain
      flags := (args.read (by region)).trans h.flags
      stored := h.stored
      only := h.only
      pool := h.pool
      gone := h.gone
      sub := h.sub
      coins := h.coins
      size := h.size
      cost := cost
      queued := h.queued
      few := h.few
      waiting := h.waiting }

/-- The invariant reads only the stack pointer and the goroutine from the registers. -/
theorem OrphanLoop.regs
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks pending q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (top : q' 2 = q 2)
    (thread : q' 27 = q 27) :
    OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks pending q' m :=
  { h with
    state := { h.state with
      run := h.state.run.scratch lib coins (fun _ _ => rfl) top thread } }

/-- A hash for which no block waits is done. -/
theorem OrphanLoop.drop
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m)
    (none : ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K) :
    OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks Ks q m :=
  { h with
    queued := fun K' mem => h.queued K' (.tail _ mem)
    few := by
      have := h.few
      rw [List.length_cons] at this
      omega
    waiting := fun K' new => by
      rcases h.waiting K' new with mem | free
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr none
        · exact .inl mem
      · exact .inr free }

end BtcLean.Impl.ISA.RV64.Chain
