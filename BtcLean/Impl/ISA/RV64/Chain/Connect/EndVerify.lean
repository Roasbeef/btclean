import BtcLean.Impl.ISA.RV64.Chain.Connect.EndBench

/-!
# The time for the scripts in `ConnectBlock`

Without worker threads there is no queue, so the function does not wait for scripts here. A caller
that only wants the checks gets its answer at this point.

Checked claims:

* `endVerify`: the function goes to the return of its memory if the caller wants the checks only.
  Otherwise it goes on with the undo data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}


/-- The function has the verdict and goes to the return of its memory. The value `y` is the one that
it returns, and there is no queue. -/
def AtCleanup (_ : ConnectSite B K r pow s b e rest n c t F m) (y : Word) (q : Nat → Word)
    (out : Memory) : Prop :=
  q 18 = 0#64 ∧ readLE out (r 2 - 3080#64) 8 = y

set_option maxRecDepth 65536 in
/-- The function adds the time for the scripts to a counter. -/
theorem endVerify (tools : EarlyTools B lib m) (regs : EarlyRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 6868#64, u, heap⟩ fun v =>
      EndAt site lib cell x coins spent o len 4054#64 (fun q out => r 15 = 1#64 ∧
          AtCleanup site 1#64 q out ∧ BlockReady p H pow b (r 11) (r 12) c out) v ∨
        EndAt site lib cell x coins spent o len 8814#64 (fun q out => r 15 = 0#64 ∧
          q 18 = 0#64 ∧ BlockReady p H pow b (r 11) (r 12) c out) v := by
  have stack := site.stack
  have u2 := regs.u2
  have queue := now.saved.queue
  have code' := connectWaits_loaded (now.saved.code .connectBlock)
  rv_run code'
  have code' := connectVerifies_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7886#64 := by subst regs'; rfl
  have w8 : w 8 = 0#64 := by subst regs'; rfl
  replace regs : EarlyRegs r w := regs.after (by subst regs'; clear u2; rv_keeps)
  clear regs' u2 queue
  refine leads_endBench .now tools regs now ready (by rw [w1]; decide) trivial ?_
  clear regs now ready
  rintro q mid regs kept - stores now ready
  have q8 := (kept 8 (by decide)).trans w8
  rw [w1]
  clear w1 stores w8 kept
  have pointer := now.pointer
  have object := now.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have counters := site.counters
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have u2 := regs.u2
  have code' := connectVerifies_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(n + 1720#64, 8)] mid out) (by region) ?_
  intro out stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7916#64 := by subst regs'; rfl
  have accept : w 10 = 16#64 ∧ w 11 = 1#64 := by subst regs'; exact ⟨rfl, rfl⟩
  have w8 : w 8 = 0#64 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 q8
    rv_keeps)
  clear regs' u2 pointer object q8
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inr (by region)))
  clear stores still counters away manager managerFixed
  refine leads_endBench .accept tools regs now ready (by rw [w1]; decide) accept ?_
  clear regs now ready
  rintro q last regs kept quiet stores now ready
  have q10 := quiet rfl
  have q8 := (kept 8 (by decide)).trans w8
  rw [w1]
  clear w1 stores quiet accept kept w8
  have u2 := regs.u2
  have just := now.saved.just
  have code' := connectVerifies_loaded (now.saved.code .connectBlock)
  rv_run code'
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code' 8 12
  refine leads_pause (known := fun out => Changes [(r 2 - 3080#64, 8)] last out ∧
    readLE out (r 2 - 3080#64) 8 = r 15) ⟨by region, by rv_fact⟩ ?_
  rintro out ⟨stores, value⟩
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), by region⟩))
  clear stores still code'
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact .done (.inr ⟨rfl, regs.after (by clear u2 q8 q10; rv_keeps),
      ⟨yes, by rv_fact, ready⟩, F', now⟩)
  · have one := site.option.resolve_left no
    rv_run code'
    exact .done (.inl ⟨rfl, regs.after (by clear u2 q8 q10; rv_keeps),
      ⟨one, ⟨by rv_fact, value.trans one⟩, ready⟩, F', now⟩)

end BtcLean.Impl.ISA.RV64.Chain
