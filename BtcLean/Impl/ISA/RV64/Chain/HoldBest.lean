import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectWhole
import BtcLean.Impl.ISA.RV64.Chain.HoldMove

/-!
  # The call of connectBestChain

  Checked claims:
  * `HoldRun.renew`: a call that can change the best chain, the index and the coins leaves a new
    storage behind. The caller goes on with it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t pc : Word} {W : Word → Word}
  {l : List BlockHeader} {c : CoinState} {depth e k j : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- A call can change the best chain, the index and the coins. -/
theorem HoldRun.renew (run : HoldRun G V C S H f n s t l W c depth e q m)
    (args : Covered [holdArgs H.sp] f) (small : j ≤ 56)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩
      ([(q 2 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)] ++ s.ranges) k out))
    (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ s' t' l' W' c', BestAfter G V C S m heap s.ranges H.b H.i H.v s' t' l' W' c' →
        HoldRun G V C S H f n s' t' l' W' c' depth (e - k) q' heap) →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨w, inside, part⟩ := args _ (.head _)
  have first : Part (q 2 + 8#64, j) (holdArgs H.sp) := by
    rw [run.top]
    exact .head small
  have sub : Covered [(q 2 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)]
      (holdRanges H.i H.v f) := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨w, .tail _ (.tail _ (.tail _ inside)), first.trans part⟩
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  obtain ⟨one, two, three, -⟩ := run.fixed (rs := f) fun r mem => ⟨r, mem, .refl⟩
  refine leads_renew run.now run.pool .nil (fun _ _ _ mem => nomatch mem) call .refl run.top
    run.thread sub (fun r mem => (sub r mem).imp fun u one => one.imp_left
      (List.mem_append_left _)) inner cheap
    fun q' heap top thread _ now _ spares ⟨renew, _, _, result⟩ frozen => ?_
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem x hit =>
    spares r (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u at_ other => by
      obtain ⟨w, one, part⟩ := sub u at_
      exact run.clear r mem w one x hit (part x other))
  refine next q' heap result (fun s' t' l' W' c' after => ?_) (fun r mem x hit off => ?_) frozen
  · obtain ⟨own, _, new⟩ := renew _ after.fresh
    exact ⟨⟨now, own, fun r mem => (new r mem).trace run.fresh,
      run.site, run.off, run.apart, run.clear, same_all run.quiet quiet, top, thread,
      after.index⟩, after.coins⟩
  · refine spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem))) x hit
      (outside_iff.mpr fun u at_ other => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
    rcases at_ with rfl | rfl | rfl | rfl
    · exact outside_iff.mp off _ (.head _) (first x other)
    · exact one r mem x other hit
    · exact two r mem x other hit
    · exact three r mem x other hit

end BtcLean.Impl.ISA.RV64.Chain
