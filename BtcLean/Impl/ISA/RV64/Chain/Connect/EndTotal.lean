import BtcLean.Impl.ISA.RV64.Chain.Connect.EndBench

/-!
# The time of the loop of `ConnectBlock`

Checked claims:

* `endTotal`: the function adds the time of the loop to a counter of the manager.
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

/-- The manager's address is still at its place. -/
theorem EndOpen.pointer (now : EndOpen site lib cell x coins spent F' o len heap) :
    readLE heap (r 10 + 80#64) 8 = n :=
  (site.manager.first now.memory.over.same 8 (by decide)).trans site.pointer

set_option maxRecDepth 65536 in
/-- The function adds the time of the loop to a counter. The slot of the fees keeps its value. -/
theorem endTotal (tools : EarlyTools B lib m) (regs : EarlyRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (slot : readLE heap (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2656#64, u, heap⟩
      (EndAt site lib cell x coins spent o len 3754#64 fun q out =>
        q 15 = readLE m (r 11 + 80#64) 8 ∧ BlockReady p H pow b (r 11) (r 12) c out ∧
          readLE out (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees) := by
  have stack := site.stack
  have code' := connectTotals_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2664#64 := by subst regs'; rfl
  replace regs : EarlyRegs r w := regs.after (by subst regs'; rv_keeps)
  clear regs'
  refine leads_endBench .now tools regs now ready (by rw [w1]; decide) trivial ?_
  clear regs now ready
  rintro q mid regs - - stores now ready
  replace slot : readLE mid (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees :=
    (read_copied (changes_copy stores (by simpa using by region))).trans slot
  rw [w1]
  clear w1 stores
  have pointer := now.pointer
  have object := now.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have counters := site.counters
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have u2 := regs.u2
  have code' := connectTotals_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(n + 1712#64, 8)] mid out) (by region) ?_
  intro out stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2692#64 := by subst regs'; rfl
  have accept : w 10 = 16#64 ∧ w 11 = 1#64 := by subst regs'; exact ⟨rfl, rfl⟩
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2 pointer object
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace slot : readLE out (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees :=
    (read_copied (changes_copy stores (by simpa using by region))).trans slot
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inr (by region)))
  clear stores still counters away manager managerFixed
  refine leads_endBench .accept tools regs now ready (by rw [w1]; decide) accept ?_
  clear regs now ready
  rintro q last regs - quiet stores now ready
  have q10 := quiet rfl
  replace slot : readLE last (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees :=
    (read_copied (changes_copy stores (by simpa using by region))).trans slot
  rw [w1]
  clear w1 stores quiet accept
  have u24 := regs.u24
  have txs := ready.txs.header.shown
  have code' := connectTotals_loaded (now.saved.code .connectBlock)
  rv_run code'
  exact .done ⟨rfl, regs.after (by clear q10 u24; rv_keeps),
    ⟨site.ready.txs.header.first now.memory.over.same 8 (by decide), ready, slot⟩, F', now⟩

end BtcLean.Impl.ISA.RV64.Chain
