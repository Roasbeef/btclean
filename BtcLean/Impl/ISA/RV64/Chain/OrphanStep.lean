import BtcLean.Impl.ISA.RV64.Chain.BlockAnswer
import BtcLean.Impl.ISA.RV64.Chain.HoldSwap
import BtcLean.Impl.ISA.RV64.Chain.OrphanState
import BtcLean.Impl.ISA.PieceCopy

/-!
  # Steps between two blocks of btcd's processOrphans

  Checked claims:
  * `OrphanState.perm`: the order of the waiting blocks does not matter.
  * `OrphanState.step`: a step that leaves the index, the pool and the waiting blocks alone
    keeps the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.Tokenizer
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {F ms os w : List (Word × Nat)} {s : BestStore} {t a : Word} {W : Word → Word} {c : CoinState}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {k count nodes depth e e' n : Nat}
  {P : Orphans} {es es' : List Orphan} {q q' : Nat → Word} {m heap : Memory}

/-- A word that reads the same has the same bytes. -/
theorem same_of_readLE (small : n ≤ 8) (eq : readLE heap a n = readLE m a n) :
    Same (a, n) m heap := fun x hit => by
  have lt : (x - a).toNat < n := hit
  have at_ : a + word (x - a).toNat = x := by
    rw [show word (x - a).toNat = x - a from BitVec.eq_of_toNat_eq (by simp [word])]
    bv_omega
  have one := readLE_byte heap a small lt
  rw [eq, readLE_byte m a small lt, at_] at one
  exact one.symm

/-- The order of the waiting blocks does not matter. -/
theorem OrphanState.perm
    (h : OrphanState G V C O S H F s t W c f T ms os k P es count nodes depth e q m)
    (perm : es'.Perm es) :
    OrphanState G V C O S H F s t W c f T ms os k P es' count nodes depth e q m := by
  have all : (ms ++ (es'.flatMap Orphan.cells ++ os)).Perm
      (ms ++ (es.flatMap Orphan.cells ++ os)) :=
    ((perm.flatMap_right Orphan.cells).append_right os).append_left ms
  have inner : (es'.flatMap Orphan.cells ++ os).Perm (es.flatMap Orphan.cells ++ os) :=
    (perm.flatMap_right Orphan.cells).append_right os
  exact
    { h with
      grants := fun r mem => h.grants r (all.mem_iff.mp mem)
      origin := fun r mem => h.origin r (all.mem_iff.mp mem)
      listed := fun K x B some => by
        obtain ⟨o, mem, rest⟩ := h.listed K x B some
        exact ⟨o, perm.mem_iff.mpr mem, rest⟩
      ready := fun o mem => h.ready o (perm.mem_iff.mp mem)
      far := fun r mem u at_ => h.far r mem u (inner.mem_iff.mp at_)
      far' := fun o mem => h.far' o (perm.mem_iff.mp mem)
      apart := h.apart.perm perm.symm fun {x y} h =>
        ⟨fun r mem u at_ => (h.1 u at_ r mem).symm, h.2.symm⟩
      fields := fun o mem => h.fields o (perm.mem_iff.mp mem)
      headers := fun o mem => h.headers o (perm.mem_iff.mp mem) }

/-- A step that leaves the index, the pool and the waiting blocks alone keeps the state. The
function still owns the best chain at the new memory. -/
theorem OrphanState.step
    (h : OrphanState G V C O S H F s t W c f T ms os k P es count nodes depth e q m)
    (lib : IndexLibrary G V) (orphans : OrphanLibrary G O H.b)
    (run : HoldRun G V C S H F [] s t (C.after c.chain).headers W c depth e' q' heap)
    (fields : ∀ o ∈ es, Same o.field m heap) (lock : Same (H.b + 124#64, 24) m heap) :
    OrphanState G V C O S { H with base := heap } F s t W c f T ms os k P es count nodes depth e'
      q' heap := by
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem => h.base ▸ run.quiet r mem
  have kept : ∀ r ∈ ms ++ (es.flatMap Orphan.cells ++ os), Same r m heap := fun r mem =>
    quiet r (h.grants r mem).1
  have state : BlocksAt G V C S H.base H.b H.i H.v s t c W f T ms k := h.base.symm ▸ h.blocks
  refine
    { run := ⟨⟨run.now, run.pool, run.fresh, run.site, run.off, run.apart, run.clear,
        fun _ _ _ _ => rfl, run.top, run.thread, run.index⟩, run.coins⟩
      base := rfl
      blocks := state.held (o := ⟨0#64, q', heap⟩) lib run fun r mem =>
        (h.grants r (List.mem_append_left _ mem)).1
      grants := h.grants
      origin := run.origin h.grants (h.base.symm ▸ h.origin)
      pool := orphans.same h.pool fun r mem =>
        kept r (List.mem_append_right _ (List.mem_append_right _ mem))
      listed := h.listed
      ready := fun o mem => (h.ready o mem).more ⟨fun _ => id, fun _ _ => rfl⟩
        (h.ready o mem).block.fresh (fields o mem) fun r at_ => kept r
          (List.mem_append_right _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨o, mem, at_⟩)))
      far := h.far
      far' := h.far'
      apart := h.apart
      fields := h.fields
      headers := h.headers
      coins := h.coins
      size := h.size
      clean := h.clean
      short := h.short
      taken := h.taken.same lock }

/-- What the function has written so far can count as the start. -/
theorem HoldRun.rebase {l : List BlockHeader} {m' : List (Word × Nat)}
    (run : HoldRun G V C S H F m' s t l W c depth e q m) :
    HoldRun G V C S { H with base := m } F m' s t l W c depth e q m :=
  ⟨⟨run.now, run.pool, run.fresh, run.site, run.off, run.apart, run.clear, fun _ _ _ _ => rfl,
    run.top, run.thread, run.index⟩, run.coins⟩

/-- The function can own more ranges. -/
theorem OrphanState.widen {F' : List (Word × Nat)}
    (h : OrphanState G V C O S H F s t W c f T ms os k P es count nodes depth e q m)
    (run : HoldRun G V C S H F' [] s t (C.after c.chain).headers W c depth e q m)
    (sub : ∀ x ∈ F, x ∈ F') :
    OrphanState G V C O S H F' s t W c f T ms os k P es count nodes depth e q m :=
  { h with run := run, fields := fun o mem => ⟨sub _ (h.fields o mem).1, (h.fields o mem).2⟩ }

end BtcLean.Impl.ISA.RV64.Chain
