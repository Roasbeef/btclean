import BtcLean.Impl.ISA.RV64.Chain.BlockAnswer
import BtcLean.Impl.ISA.RV64.Chain.HoldOwn

/-!
  # A function that owns the best chain starts again

  A call can replace the whole storage of the best chain, and new objects can become inputs. Then
  the rest of the function is a run of its own.

  Checked claims:
  * `Now.hold`: the state of the rest of the function.
  * `HoldRun.fix`: new objects become inputs.
  * `HoldRun.older`: new storage may take more ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f l' n ks N : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

/-- The rest of the function starts with the inputs `N`, the storage of `s` and the ranges
`ks`. -/
theorem Now.hold (now : Now G S H.entry H.sp depth (holdRanges H.i H.v f) l' n e m)
    (pool : Pool G S H.entry H.sp l' (ks ++ s.ranges) m)
    (inside : Covered (holdRanges H.i H.v f) l') (last : ∀ r ∈ N, Lasting G m r)
    (far : ∀ r ∈ holdRanges H.i H.v f, Away r N) (far' : ∀ r ∈ ks ++ s.ranges, Away r N)
    (cross : ∀ r ∈ ks, Away r s.ranges) (offs : ∀ r ∈ ks, Off G r)
    (fresh : ∀ r ∈ ks ++ s.ranges, Fresh G H.entry.mem m H.old r)
    (site : BestSite G S H.b H.i H.v) (off : Off G (H.v, 32))
    (apart : (holdRanges H.i H.v f).Pairwise Apart) (top : q 2 = H.sp) (thread : q 27 = G.thread)
    (index : BestIndex G V (S.keep m N) m H.i H.v s t l W)
    (coins : C.holds (S.keep m N) m H.b s.coins c) :
    HoldRun G V C (S.keep m N) (H.rest m e f ks s.ranges) f [] s t l W c depth e q m ∧
    Grants G (S.keep m N) (H.rest m e f ks s.ranges) ks ∧
    HoldNext G H (H.rest m e f ks s.ranges).entry (ks ++ s.ranges) := by
  have more : Extends S (S.keep m N) := extends_keep now.world.still
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have whole (pc : Word) (u : Nat → Word) (base : u 2 = H.entry.base) := by
    have now := now
    have pool := pool
    have entry : H.entry = ⟨u 2, H.entry.writes, H.entry.cost, H.entry.mem⟩ := by rw [base]
    rw [entry] at now pool
    exact now.own_run (pc := pc) pool last self inside far far'
  obtain ⟨own, pool₂, plain, -⟩ := whole 0#64 (fun _ => H.entry.base) rfl
  have near : ∀ r ∈ ks ++ s.ranges, Away r (holdRanges H.i H.v f) := pool₂.away
  refine ⟨⟨⟨{ own with held := fun r mem => ?_ }, { pool₂ with
      able := fun r mem => pool₂.able r (List.mem_append_right _ mem)
      held := fun r mem => pool₂.held r (List.mem_append_right _ mem)
      mine := fun r mem => pool₂.mine r (List.mem_append_right _ mem)
      away := fun r mem u at_ => (List.mem_append.mp at_).elim
        (pool₂.away r (List.mem_append_right _ mem) u) fun at_ => (cross u at_ r mem).symm },
      fun r mem x hit => ?_, { site with
        own := more.within site.own
        index := (more.read (site.own.part (by region))).trans site.index
        view := (more.read (site.own.part (by region))).trans site.view }, off, apart,
      fun r mem => near r (List.mem_append_left _ mem), fun _ _ _ _ => rfl, top, thread, index⟩,
      coins⟩, fun r mem => ?_, ⟨rfl, fun r m' new => ?_, fun pc u out o base => ?_⟩⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact own.held r mem
    · exact pool₂.held r (List.mem_append_left _ mem)
  · obtain ⟨able, plain, live, -⟩ :=
      plain r (List.mem_append_right _ (List.mem_append_right _ mem)) x hit
    exact ⟨able, plain, live, fun _ => ⟨r, List.mem_append_right _ mem, hit⟩⟩
  · exact ⟨mem, pool₂.able r (List.mem_append_left _ mem), offs r mem,
      pool₂.mine r (List.mem_append_left _ mem)⟩
  · exact new.chain fresh now.live
  · exact (whole pc u base).2.2.2 out o

/-- The new objects `N` become inputs. The rest of the function keeps the ranges `ks`. -/
theorem HoldRun.fix (run : HoldRun G V C S H f n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (grants : Grants G S H ks)
    (made : ∀ r ∈ N, Fresh G H.entry.mem m [] r)
    (far : ∀ r ∈ holdRanges H.i H.v f, Away r N) (far' : ∀ r ∈ ks ++ s.ranges, Away r N)
    (cross : ∀ r ∈ ks, Away r s.ranges) (first : ∀ r ∈ ks, r ∈ H.old) :
    HoldRun G V C (S.keep m N) (H.rest m e f ks s.ranges) f [] s t l W c depth e q m ∧
    Grants G (S.keep m N) (H.rest m e f ks s.ranges) ks ∧
    HoldNext G H (H.rest m e f ks s.ranges).entry (ks ++ s.ranges) := by
  have more : Extends S (S.keep m N) := extends_keep run.now.world.still
  have front : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) := fun r mem =>
    ⟨r, List.mem_append_left _ mem, .refl⟩
  have maps := (run.toHoldState.grants_pool (ks := []) grants fun _ _ _ mem => nomatch mem).less
    (qs := holdRanges H.i H.v f) fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  exact Now.hold (run.now.less self front self le_rfl le_rfl) (maps.join (run.pool.less front))
    self (fun r mem => (made r mem).lasting run.now.first fun _ mem => (nomatch mem)) far far'
    cross (fun r mem => (grants r mem).2.2.1) (run.stays grants first) run.site run.off run.apart
    run.top run.thread (run.index.lift more) (coins.extend run.coins more)

/-- New storage may take more ranges. -/
theorem HoldRun.older (run : HoldRun G V C S H f n s t l W c depth e q m)
    (gs : List (Word × Nat)) :
    HoldRun G V C S { H with old := gs ++ H.old } f n s t l W c depth e q m :=
  ⟨{ run.toHoldState with
      fresh := fun r mem => (run.fresh r mem).more (List.subset_append_right _ _) }, run.coins⟩

end BtcLean.Impl.ISA.RV64.Chain
