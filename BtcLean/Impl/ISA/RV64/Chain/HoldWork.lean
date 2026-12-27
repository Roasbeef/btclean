import BtcLean.Impl.ISA.RV64.Chain.Go.Fewer
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # Calls that write only the ranges of a function that owns the best chain

  Checked claims:
  * `HoldRun.work`: such a call keeps the best chain and the coins.
  * `HoldRun.take`: the function takes a lock in one of its ranges.
  * `HoldRun.free`: it frees the lock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs : List (Word × Nat)} {s : BestStore} {t pc p : Word} {W : Word → Word}
  {l : List BlockHeader} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- A call that writes only the ranges of the function keeps the best chain and the coins. -/
theorem HoldRun.work (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k out)) (sub : Covered rs f)
    (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap → HoldRun G V C S H f n s t l W c depth (e - k) q' heap →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have left {v : List (Word × Nat)} (h : Covered v (holdRanges H.i H.v f)) :
      Covered v (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := h r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  obtain ⟨one, two, three, far⟩ := run.fixed sub
  refine leads_keep run.now run.pool call .refl run.top run.thread wide (left wide)
    (left fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' heap top thread _ now _ spares ⟨pool, bytes, result⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have third : Same (H.v, 32) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  exact next q' heap result ⟨run.toHoldState.next lib now pool run.apart run.clear
    (fun r mem => same (List.mem_append_right _ mem) (far r mem)) bytes
    (run.index.lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
    (fun x hit => third x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit))
    ((third.read (by region)).trans run.index.free) top thread,
      coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
    (fun r mem => spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem)))) frozen

/-- `Lock` takes the lock at `p`. -/
theorem HoldRun.take (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (locks : Linked G.p BtcdLockRV64.image m)
    (arg : q 10 = p) (sub : Covered [(H.sp + 8#64, 8), (p, 24)] f)
    (apart : Apart (H.sp + 8#64, 8) (p, 24)) (deep : G.deep + 32 ≤ depth)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 4 (p, 24)) (free : LockAt m p 0#64 0#64 0#64)
    (link : (q 1).toNat % 2 = 0)
    (next : ∀ q' heap, LockAt heap p 1#64 0xc0000000#64 0#64 →
      HoldRun G V C S H f n s t l W c depth e q' heap →
      Spares f [(H.sp + 8#64, 8), (p, 24)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64WriteLockBase, q, m⟩ post := by
  have top := run.top
  subst arg
  have ready := (run.ready (rs := [(H.sp + 8#64, 8), (q 10, 24)]) (qs := []) (k := 0) link sub
    (fun _ mem => nomatch mem) deep (Nat.zero_le _) ⟨List.forall_mem_singleton.mpr apart,
      fun _ mem => (nomatch mem), trivial⟩).smaller (l' := []) fun _ mem => (nomatch mem)
  have call := leads_writeLock locks (by rw [top]; exact ready) (by rw [top]; exact spill) lock free
  rw [top] at call
  exact run.work lib coins call sub (Nat.zero_le _) next

/-- `Unlock` frees the lock at `p`. -/
theorem HoldRun.free (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (locks : Linked G.p BtcdLockRV64.image m)
    (arg : q 10 = p) (sub : Covered [(H.sp + 8#64, 8), (p, 24)] f)
    (apart : Apart (H.sp + 8#64, 8) (p, 24)) (deep : G.deep + 48 ≤ depth)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 4 (p, 24))
    (taken : LockAt m p 1#64 0xc0000000#64 0#64) (link : (q 1).toNat % 2 = 0)
    (next : ∀ q' heap, LockAt heap p 0#64 0#64 0#64 →
      HoldRun G V C S H f n s t l W c depth e q' heap →
      Spares f [(H.sp + 8#64, 8), (p, 24)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64WriteUnlockBase, q, m⟩ post := by
  have top := run.top
  subst arg
  have ready := (run.ready (rs := [(H.sp + 8#64, 8), (q 10, 24)]) (qs := []) (k := 0) link sub
    (fun _ mem => nomatch mem) deep (Nat.zero_le _) ⟨List.forall_mem_singleton.mpr apart,
      fun _ mem => (nomatch mem), trivial⟩).smaller (l' := []) fun _ mem => (nomatch mem)
  have call := leads_writeUnlock locks (by rw [top]; exact ready) (by rw [top]; exact spill) lock
    taken
  rw [top] at call
  exact run.work lib coins call sub (Nat.zero_le _) next

end BtcLean.Impl.ISA.RV64.Chain
