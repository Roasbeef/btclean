import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldView
import BtcLean.Impl.ISA.RV64.Chain.HoldWork
import BtcLean.Impl.ISA.RV64.Chain.ProcessExit
import BtcLean.Impl.ISA.RV64.Chain.ProcessSlots

/-!
  # The returns of btcd's ProcessBlock

  Checked claims:
  * `leads_processUnlock`: the deferred function frees the lock.
  * `leads_processReturn`: each path of the function frees the lock and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {p : Word} {r : Nat → Word}
  {m : Memory}

set_option maxRecDepth 65536 in
/-- The deferred function frees the lock whose address is in the closure at X26. -/
theorem leads_processUnlock (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m)
    (ready : Ready G S r m [(p, 24)] [(r 26, 16)] (G.deep + 48 + 16) 0)
    (lock : Owned G.p.readable G.p.writable 4 (p, 24)) (shown : Shown G.p.readable 8 (r 26, 16))
    (at_ : readLE m (r 26 + 8#64) 8 = p) (taken : LockAt m p 1#64 0xc0000000#64 0#64) :
    Leads G.p G.lib ⟨0x2ea678#64, r, m⟩ (Returned G ⟨0x2ea678#64, r, m⟩ [(p, 24)] 0 fun _ heap =>
      LockAt heap p 0#64 0#64 0#64) := by
  go_start 16
  go_run
  go_call leads_writeUnlock locks with q heap free
  · exact taken.same (by region)
  go_run
  go_return
  exact free

/-- The code at `a` frees the lock and returns the four results in the frame. -/
def ReturnsAt (G : Program) (V : IndexView) (C : CoinView) (a : Word) : Prop :=
  ∀ {S : Given} {H : HoldSite} {n : List (Word × Nat)} {s : BestStore} {t back' x g : Word}
    {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word}
    {m : Memory} {r₀ r₁ e₀ e₁ : Word}, IndexLibrary G V → CoinLibrary G V C H.b →
    Linked G.p BtcdLockRV64.image m → Linked G.p BtcdBlockRV64.image m →
    Linked G.p ProcessExit.image m → G.deep + 512 ≤ depth →
    HoldRun G V C S H (processFrame H) n s t l W c depth e q m →
    Owned G.p.readable G.p.writable 8 (H.sp, 288) →
    Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24) →
    ProcessSlots H.sp back' H.b x g m → back'.toNat % 2 = 0 →
    LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64 → readLE m (H.sp + 61#64) 1 = r₀ →
    readLE m (H.sp + 60#64) 1 = r₁ → readLE m (H.sp + 72#64) 8 = e₀ →
    readLE m (H.sp + 80#64) 8 = e₁ →
    Leads G.p G.lib ⟨a, q, m⟩ fun o => o.pc = back' ∧ o.regs 2 = H.sp + 288#64 ∧
      o.regs 27 = G.thread ∧ o.regs 10 = r₀ ∧ o.regs 11 = r₁ ∧ o.regs 12 = e₀ ∧
      o.regs 13 = e₁ ∧ LockAt o.mem (H.b + 124#64) 0#64 0#64 0#64 ∧
      ∃ q', HoldRun G V C S H (processFrame H) n s t l W c depth e q' o.mem

set_option hygiene false in
/-- Run one copy of the return. -/
local macro (name := processReturnTactic) "process_return" : tactic => `(tactic|
  (intro S H n s t back' x g l W c depth e q m r₀ r₁ e₀ e₁ lib coins locks code exits deep run
     frame lock slots even taken main alone error error'
   obtain ⟨back, chain, block, flags, closure, entry, place⟩ := slots
   hold_facts
   go_run
   hold_call (run.scratch lib coins ?_ ?_ ?_).work lib coins
     (leads_processUnlock (S := S) locks code ?_ lock ?_ ?_ ?_) ?_ (Nat.zero_le _)
     with [q₁, heap] free
   · refine ((run.scratch lib coins ?_ ?_ ?_).ready (rs := [(H.b + 124#64, 24)])
       (qs := [(H.sp + 144#64, 16)]) ?_ ?_ ?_ (d := G.deep + 48 + 16) (k := 0) (by omega)
         (Nat.zero_le _) ?_).smaller (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
     all_goals hold_side
   · exact taken.same (by region)
   go_run
   rw [even_target _ even]
   exact .done ⟨rfl, by simp only [↓readPut], run.thread, by go_side, by go_side,
     by go_side, by go_side, free, q₁, run⟩))

set_option maxRecDepth 65536 in
/-- The return after a block that has joined the index. -/
private theorem returns_done : ReturnsAt G V C 0x2ea25c#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after an orphan that is not valid. -/
private theorem returns_orphans : ReturnsAt G V C 0x2ea28a#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after an error of maybeAcceptBlock. -/
private theorem returns_accept : ReturnsAt G V C 0x2ea2b8#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after a new orphan. -/
private theorem returns_orphan : ReturnsAt G V C 0x2ea364#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after an error of checkBlockSanity. -/
private theorem returns_sanity : ReturnsAt G V C 0x2ea526#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after a known orphan. -/
private theorem returns_orphanKnown : ReturnsAt G V C 0x2ea592#64 := by process_return

set_option maxRecDepth 65536 in
/-- The return after a known block. -/
private theorem returns_known : ReturnsAt G V C 0x2ea5fe#64 := by process_return

/-- The function frees the lock and returns its four results. -/
theorem leads_processReturn (k : ProcessExit) : ReturnsAt G V C k.start := by
  cases k
  · exact returns_done
  · exact returns_orphans
  · exact returns_accept
  · exact returns_orphan
  · exact returns_sanity
  · exact returns_orphanKnown
  · exact returns_known

end BtcLean.Impl.ISA.RV64.Chain
