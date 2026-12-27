import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn
import BtcLean.Impl.ISA.X86.Chain.BtcdViewRead
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze

/-!
  # Reading a chain view that the caller can change

  The functions that read a view treat it as an input. A caller such as
  maybeAcceptBlockHeader changes the view later. During such a call the view is
  still an input.

  Checked claims:
  * `leads_tipNow`: `Tip` returns the last node of the view.
  * `leads_forkNow`: `FindFork` returns the last common node of the view and a
    chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Extends Given Lasting Separate ViewIn back extends_keep)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (ForkAt)
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {p t : Word} {cap : Nat}
  {f : Flags} {fs : Word}
  {l : List BlockHeader} {rs K : List (Word × Nat)} {depth cost : Nat}

/-- During a call, ranges that the callee only reads can be inputs. -/
private theorem ready_with (ready : Ready G S r m rs K depth cost)
    (last : ∀ s ∈ K, Lasting G.base m s) : Ready G (S.keep m K) r m rs [] depth cost := by
  have away : ∀ s ∈ rs, Away s K := by
    have h := ready.separate
    clear ready
    induction rs with
    | nil => exact fun _ mem => by cases mem
    | cons a rs ih =>
      exact List.forall_mem_cons.mpr ⟨fun t mem => h.1 t (List.mem_append_right _ mem), ih h.2⟩
  have alone : Separate rs [] := by
    have h := ready.separate
    clear ready away
    induction rs with
    | nil => trivial
    | cons a rs ih =>
      exact ⟨fun t mem => h.1 t (by rw [List.append_nil] at mem; exact List.mem_append_left _ mem),
        ih h.2⟩
  exact { ready.keep last away with
    shown := fun _ mem => by cases mem
    separate := alone }

/-- `Tip` returns the last node of the view. -/
theorem leads_tipNow (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 4)] [(r 0 + 8#64, 24), (p, 8 * cap)]
      (G.deep + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (object : Owned (reads G.p) (writes G.p) 8 (r 0, 32))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewIn G.base S m (r 0) p t cap l)
    (last : ∀ s ∈ [(r 0 + 8#64, 24), (p, 8 * cap)], Lasting G.base m s) :
    Leads G.p G.lib ⟨btcdAMD64ViewTipBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewTipBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0, 4)] 0 fun q heap =>
        q 0 = t ∧ readLE heap (r 0) 4 = 0#64) :=
  leads_viewTip code (ready_with ready last) spill (by region) free
    (view.at_ ready.world.still (show Shown (reads G.p) 8 (r 0 + 8#64, 24) by region)
      array.toShown)

/-- `FindFork` returns the last common node. -/
theorem leads_forkNow {a : List BlockHeader} (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 4)] [(r 0 + 8#64, 24), (p, 8 * cap)]
      (G.deep + 16 + 40) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (object : Owned (reads G.p) (writes G.p) 8 (r 0, 32))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewIn G.base S m (r 0) p t cap l)
    (last : ∀ s ∈ [(r 0 + 8#64, 24), (p, 8 * cap)], Lasting G.base m s)
    (chain : ChainAt G.base S (r 3) a) :
    Leads G.p G.lib ⟨btcdAMD64ViewForkBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewForkBase, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 4)] 0 fun q heap =>
        (∃ c, ForkAt S (r 3) a t l c ∧ q 0 = back S (r 3) (a.length - c)) ∧
          readLE heap (r 0) 4 = 0#64) := by
  have e : Extends S (S.keep m [(r 0 + 8#64, 24), (p, 8 * cap)]) := extends_keep ready.world.still
  refine (leads_viewFork (a := a) code (ready_with ready last) spill (by region) free
    (view.at_ ready.world.still (show Shown (reads G.p) 8 (r 0 + 8#64, 24) by region)
      array.toShown) (e.chain chain)).mono fun q back =>
      { back with out := ⟨?_, back.out.2⟩ }
  obtain ⟨c, fork, at_⟩ := back.out.1
  have walk (k : Nat) := e.back chain (k := a.length - k) (Nat.sub_le _ _)
  have walk' (k : Nat) := e.back view.chain (k := l.length - k) (Nat.sub_le _ _)
  refine ⟨c, ⟨fork.le, fork.le', ?_, fun d pos low low' => ?_⟩, at_.trans (walk c)⟩
  · rw [← walk, ← walk']
    exact fork.meet
  · rw [← walk, ← walk']
    exact fork.last d pos low low'

end BtcLean.Impl.ISA.X86.Chain
