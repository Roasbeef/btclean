import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldSave
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldWork

/-!
  # btcd tells its subscribers about a new block

  The function maybeAcceptBlock runs with the lock of the BlockChain. It frees the lock while the
  subscribers get the new block, and then it takes the lock again.

  Checked claims:
  * `leads_relock`: the deferred function takes the lock.
  * `leads_joinNotice`: the function that frees the lock and calls `sendNotification`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp x p : Word} {W : Word → Word}
  {c : CoinState} {depth d e T j : Nat} {q r : Nat → Word} {m : Memory} {B : BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The deferred function takes the lock whose address is in the closure at X26. -/
theorem leads_relock (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m)
    (ready : Ready G S r m [(p, 24)] [(r 26, 16)] (G.deep + 48) 0)
    (lock : Owned G.p.readable G.p.writable 4 (p, 24)) (shown : Shown G.p.readable 8 (r 26, 16))
    (at_ : readLE m (r 26 + 8#64) 8 = p) (free : LockAt m p 0#64 0#64 0#64) :
    Leads G.p G.lib ⟨0x2dc290#64, r, m⟩ (Returned G ⟨0x2dc290#64, r, m⟩ [(p, 24)] 0 fun _ heap =>
      LockAt heap p 1#64 0xc0000000#64 0#64) := by
  go_start 16
  go_run
  go_call leads_writeLock locks with q heap taken
  · exact free.same (by region)
  go_run
  go_return
  exact taken

set_option maxRecDepth 65536 in
/-- The function frees the lock of the BlockChain, calls `sendNotification` and takes the lock
again. -/
theorem leads_joinNotice (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (save : SaveLibrary G V C H.b g) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m) (coinCode : Linked G.p C.code m)
    (run : HoldRun G V C S H f n s t (C.after c.chain).headers W c depth e q m)
    (split : d + 80 ≤ depth) (deep : G.deep + 48 ≤ d)
    (deep' : C.deep ≤ d) (use : Covered [(H.sp + 8#64, 16), (H.b + 124#64, 24)] f)
    (leave : Covered b f) (far : ∀ r ∈ b, Away r [(H.sp + 8#64, 16), (H.b + 124#64, 24)])
    (apart : Apart (H.sp + 8#64, 16) (H.b + 124#64, 24))
    (cover : ∀ r ∈ f, ∀ x, Hits r x →
      ∃ u ∈ [(H.sp + 8#64, 16), (H.b + 124#64, 24)] ++ b, Hits u x)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (first : Shown G.p.readable 1 (H.b, 1)) (even : (q 1).toNat % 2 = 0) (a₀ : q 10 = H.b)
    (a₁ : q 11 = x) (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64)
    (settled : c.ahead = none) (block : c.blocks x B j) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x2dc208#64, q, m⟩ fun o => o.pc = q 1 ∧ (∀ r ∈ b, Same r m o.mem) ∧
      LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧ ∃ cs k, k ≤ c.count + B.size ∧
        HoldRun G V C S H f n { s with coins := cs } t (C.after c.chain).headers W
          { c with count := k } depth (e - C.cost T) o.regs o.mem := by
  obtain ⟨sp, at_⟩ : ∃ sp, H.sp = sp + 80#64 := ⟨H.sp - 80#64, by bv_omega⟩
  have here : H.sp + 8#64 = sp + 88#64 := by rw [at_]; bv_omega
  rw [here] at use far apart cover spill
  have sub : sp = H.sp - BitVec.ofNat 64 80 := by rw [at_]; bv_omega
  have top' : q 2 = sp + 80#64 := run.top.trans at_
  have bound := Stack.bound_below run.now.stack (n := 0) (e := 0) rfl (by omega)
  rw [at_] at bound
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have thread := run.thread
  have frame := Stack.owned run.now.stack (n := 80) (by omega) (by decide)
  rw [← sub] at frame
  have was := run
  replace run := run.enter (d := d) (a := [(sp + 88#64, 16), (H.b + 124#64, 24)])
    (q' := Btcd.RiscV.put q 2 sp) sub split (by decide) use (List.pairwise_pair.mpr apart)
      leave far rfl thread
  simp only [BitVec.add_assoc, addLiterals] at bound
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).free lib coins locks (p := H.b + 124#64) ?_ ?_ ?_
    (by omega) ?_ lock ?_ ?_ with [q₁, heap] freed
  · exact taken.same (by region)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).notice lib coins save coinCode deep' ?_ ?_ ?_ ?_ ?_ ?_
    ?_ settled block ?_ fits cheap with [cs, k, q₂, heap] ⟨few, freed'⟩
  · exact freed.same (by region)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).work lib coins
    (leads_relock (S := S) locks code ?_ lock ?_ ?_ ?_) ?_ (Nat.zero_le _) with [q₃, heap] taken
  · refine ((run.scratch lib coins ?_ ?_ ?_).ready (rs := [(H.b + 124#64, 24)])
      (qs := [(sp + 56#64, 16)]) ?_ ?_ ?_ deep (Nat.zero_le _) ?_).smaller
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
    all_goals hold_side
  · exact freed'.same (by region)
  go_run
  rw [even_target _ even]
  exact .done ⟨rfl, fun r mem => run.quiet r (List.mem_append_left _ mem), taken, cs, k, few,
    was.leave (g := []) run (fun r mem => .tail _ mem) cover (List.nil_sublist _)
      (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) at_.symm run.thread⟩

end BtcLean.Impl.ISA.RV64.Chain
