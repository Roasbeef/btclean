import BtcLean.Impl.ISA.RV64.Chain.HoldView
import BtcLean.Impl.ISA.X86.Chain.HoldCall

/-!
  # A new view of the coins in a reorganization on x86-64

  The function verifyReorganizationValidity creates an empty map for the entries of a view of
  the coins. The map is new, so the function keeps it like the objects of its caller. When the
  view is complete, its object and the map join the storage of the coins.

  Checked claims:
  * `HoldCall.small`: `makemap_small` returns an empty map.
  * `HoldRun.deposit`: the object and the map join the storage of the coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView same_all)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n hs : List (Word × Nat)} {s : BestStore} {t fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e : Nat} {q : Nat → Word} {g : Flags}
  {m b : Memory} {post : State → Prop} {r : Word × Nat}

/-- `makemap_small` returns an empty map. -/
theorem HoldCall.small (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (deep : G.deep ≤ depth)
    (cheap : G.fee ≤ e)
    (next : ∀ hs q' g' heap, C.empty heap (q' 0) hs ∧ Guests G.base S H s hs heap →
      HoldRun G V C S (H.hosting hs heap) f n s t l W c depth (e - G.fee) q' heap →
      Spares f [] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x486580#64, q, g, m, fs⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  refine leads_renew (rs := []) (hs := []) run.now .nil run.pool (fun _ mem => (nomatch mem))
    (coins.small S q g m fs (leads_ready run.now .refl run.link run.high (fun _ mem => nomatch mem)
      run.regs.forward run.regs.low run.regs.high run.regs.top run.regs.thread none none none deep
        cheap trivial)) .refl run.regs.top none none
      (fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩) cheap
      fun q' g' heap top same' forward _ now _ spares ⟨renew, pool, bytes, hs, new, empty⟩ frozen =>
        ?_
  rw [run.regs.top]
  obtain ⟨own, far, fresh⟩ := renew hs new
  have same (r : Word × Nat) (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m heap :=
    fun x hit => spares r mem x hit (outside_iff.mpr fun _ mem => nomatch mem)
  have quiet (r : Word × Nat) (mem : r ∈ H.kept) : Same r m heap :=
    same r (List.mem_append_right _ mem)
  have next' := HoldCore.next run.toHoldRun lib coins now pool run.apart run.clear quiet bytes
    (run.index.lock.same (same _ (.head _))) (same _ (.tail _ (.head _)))
    (fun x hit => same _ (.tail _ (.tail _ (.head _))) x
      ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    (((same _ (.tail _ (.tail _ (.head _)))).read (by region)).trans run.index.free)
  refine next hs q' g' heap ⟨empty, fun r mem => ⟨fresh r mem, own.able r mem, fun u at_ =>
    (List.mem_append.mp at_).elim (far r mem u) fun at_ =>
      own.away r mem u (List.mem_append_right _ at_)⟩,
    same_all run.quiet quiet⟩ ⟨⟨⟨{ now with held := fun r mem => ?_ }, { pool with away := ?_ },
      next'.fresh, run.site, run.off, run.apart, fun r mem => ?_, fun r _ _ _ => rfl, next'.top,
        next'.thread, next'.index⟩, next'.coins⟩, run.high, run.regs.back top same' forward⟩
          (fun r mem => spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem)))) frozen
  · rcases List.mem_append.mp mem with mem | mem
    · exact now.held r (List.mem_append_left _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact own.held r mem
      · exact now.held r (List.mem_append_right _ mem)
  · intro r mem u at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact pool.away r mem u (List.mem_append_left _ at_)
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact (far u at_ r mem).symm
      · exact pool.away r mem u (List.mem_append_right _ at_)
  · rcases List.mem_append.mp mem with mem | mem
    · exact fun u at_ => own.away r mem u (List.mem_append_left _ at_)
    · exact run.clear r mem

/-- The object `r` and the map join the storage of the coins. -/
theorem HoldRun.deposit
    (run : HoldRun G V C S (H.hosting hs b) (r :: f) n s t l W c depth e q m)
    (guests : Guests G.base S H s hs b) (new : r ∈ n)
    (held : C.holds S m H.b (r :: (hs ++ s.coins)) c') :
    HoldRun G V C S H f n { s with coins := r :: (hs ++ s.coins) } t l W c' depth e q m :=
  ⟨run.toHoldRun.deposit guests new held, run.high, run.regs⟩

end BtcLean.Impl.ISA.X86.Chain
