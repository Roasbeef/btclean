import BtcLean.Impl.ISA.RV64.Chain.Connect.EndMarks
import BtcLean.Impl.ISA.RV64.Chain.Connect.CloseBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.EntryHash

/-!
# `ConnectBlock` moves the best block of the view

The function reads the hash from the entry of the block and gives it to the view. From now on the
view belongs to the new block.

Checked claims:

* `endBest`: after this step the view has the hash of the block as its best block, and the function
  goes to the return of its memory with the answer true.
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


private theorem restore_word (m : Memory) (a : Word) :
    Btcd.RiscV.storeLE 8 m a (readLE m a 8) = m := by
  funext x
  by_cases small : (x - a).toNat < 8
  · simp only [Btcd.RiscV.storeLE, ite_eq_left small]
    have addr : m x = m (a + BitVec.ofNat 64 (x - a).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    apply Eq.trans _ addr.symm
    generalize (x - a).toNat = k at small ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases k <;> interval_cases j <;> simp [readLE]
  · simp only [Btcd.RiscV.storeLE, ite_eq_right small]

set_option maxRecDepth 65536 in
/-- The function sets the best block of the view. -/
theorem endBest (tools : EarlyTools B lib m)
    {fails : Prop}
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails) (regs : EarlyRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap) (here : AtRaised site u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 8980#64, u, heap⟩
      (CleanupAt site lib cell (some b.header.hash) coins spent o len 4054#64 (AtRaised site)) := by
  obtain ⟨⟨u18, value⟩, ready, raised⟩ := here
  have stack := site.stack
  have u2 := regs.u2
  have u9 := regs.u9
  have u26 := regs.u26
  have entry : EntryAt p e.1 e.2 rest m := site.branch.1
  obtain ⟨text, pointer, bytes⟩ := entry.hash
  have links := entry.links
  obtain ⟨given, fixed⟩ := links
  have word : readLE heap e.1 8 = text :=
    (entry.links.first now.memory.over.same 8 (by decide)).trans pointer
  rw [← site.tip] at word given
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 8994#64 := by subst regs'; rfl
  have w9 : w 9 = r 14 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1336#64 := by
    subst regs'
    change r 2 + 18446744073709550280#64 = r 2 - 1336#64
    bv_decide
  have w11 : w 11 = text := by subst regs'; rfl
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  have w19 : w 19 = w 19 := rfl
  have w21 : w 21 = r 2 - 1336#64 := by
    subst regs'
    change r 2 + 18446744073709550280#64 = r 2 - 1336#64
    bv_decide
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u9 u26 u18
    rv_keeps)
  clear regs' u2 u9 u26 u18 w19
  have below : w 2 - 4144#64 = r 2 - 7264#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 7264#64, 4144) (connectStack r) := by region
  have dst : Part (r 2 - 1336#64, 32) (connectStack r) := by region
  have over := now.memory.over
  have mine := over.mine _ (.head _)
  have apartF : ∀ f ∈ F', Apart f (connectStack r) := fun f mem =>
    over.away _ (.head _) f (List.mem_append_left _ mem)
  have call := leads_entryHash (r := w) now.saved.host now.saved.links (bytes := e.2.hash.bytes)
    (m := heap) (by rw [w1]; decide) (by rw [below]; region)
    (by rw [w11]; exact bytes.frozen over.same) (by rw [Hash256.bytes]; exact e.2.hash.length_val)
    (by rw [w10]; region) (by rw [below, w10]; region)
  refine leads_after call now.saved.host.keep ?_
  rw [w1, w10, below]
  rintro q out top kept stores ⟨result, spelled⟩ still
  have parts : ∀ z ∈ [(r 2 - 1336#64, 32), (r 2 - 7264#64, 4144)], EndPlace r n z := by
    rv_each ⟨.inl (scratch_objects (by region)), end_calls (by region)⟩
  have marked : (r 13 + 84#64, 8) ∈ connectOutside r n := by simp
  have markPart : Part (r 13 + 88#64, 4) (r 13 + 84#64, 8) := by region
  have markGap : Apart (r 13 + 84#64, 8) (connectStack r) := (site.gaps _ marked).1
  replace value : readLE out (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by
      rv_each ⟨(show Apart (r 2 - 1336#64, 32) (r 2 - 3080#64, 8) by region),
        (show Apart (r 2 - 7264#64, 4144) (r 2 - 3080#64, 8) by region)⟩))).trans value
  replace raised : Raised (readLE out (r 13 + 88#64) 4) := by
    rw [read_copied (changes_copy stores (by
      rv_each ⟨(markGap.symm.mono dst).mono_right markPart,
        (markGap.symm.mono low).mono_right markPart⟩))]
    exact raised
  have step := now.since stores parts
  replace ready := now.ready ready (now.through step still parts) still fun z mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (scratch_objects (by region))
    · exact .inl (scratch_calls (by region))
  replace now := now.stores stores still parts
  have q9 := (kept 9 (by decide)).trans w9
  have q18 := (kept 18 (by decide)).trans w18
  have q21 := (kept 21 (by decide)).trans w21
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w9 w10 w11 w18 w21 below kept top stores step still over mine apartF word
  have u2 := regs.u2
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 9006#64 := by subst regs'; rfl
  have w10 : w 10 = r 14 := by subst regs'; rfl
  have w11 : w 11 = r 2 - 1336#64 := by
    subst regs'
    change r 2 + 18446744073709550280#64 = r 2 - 1336#64
    bv_decide
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 q9 q18 q21
    rv_keeps)
  clear regs' u2 q9 q18 q21
  have below : w 2 - 4128#64 = r 2 - 7248#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 7248#64, 4128) (connectStack r) := by region
  have over := now.memory.over
  have mine := over.mine _ (.head _)
  have apartF : ∀ f ∈ F', Apart f (connectStack r) := fun f mem =>
    over.away _ (.head _) f (List.mem_append_left _ mem)
  have call := store.best (r := w) (x := e.2.hash) (coins := coins) (F := F') over.same
    (by rw [w1]; decide) (by rw [below]; region) (by rw [below]; exact taken_part mine low)
    (by rw [below]; exact fun f mem => (apartF f mem).mono_right low)
    (by rw [w11]; exact (show Owned p.readable p.writable 1 (r 2 - 1336#64, 32) by
      region).toShown)
    (by rw [below, w11]; region)
    (by rw [w11]; exact fun f mem => (apartF f mem).mono_right dst)
    (by rw [w11]; exact spelled) (by rw [w10]; exact over.view)
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, w10, below]
  rintro q out top kept - ⟨step, view, best⟩ still
  have parts : ∀ z ∈ [(r 2 - 7248#64, 4128)], EndPlace r n z :=
    List.forall_mem_singleton.mpr (end_calls (by region))
  have pointGap : Apart (r 2 - 7248#64, 4128) (r 2 - 3080#64, 8) := by region
  replace value : readLE out (r 2 - 3080#64) 8 = 1#64 := by
    have slot : Part (r 2 - 3080#64, 8) (connectStack r) := by region
    exact (read_copied (step.copy (a := r 2 - 3080#64) (n := 8) (taken_part mine slot)
      (List.forall_mem_append.mpr ⟨fun f mem => (apartF f mem).mono_right slot,
        List.forall_mem_singleton.mpr pointGap⟩))).trans value
  have wide : (r 13 + 84#64, 8) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ marked)
  replace raised : Raised (readLE out (r 13 + 88#64) 4) := by
    rw [read_copied (step.copy (a := r 13 + 88#64) (n := 4)
      (taken_part (over.mine _ wide) markPart) (List.forall_mem_append.mpr ⟨fun f mem =>
        (over.away _ wide f (List.mem_append_left _ mem)).mono_right markPart,
        List.forall_mem_singleton.mpr ((markGap.symm.mono low).mono_right markPart)⟩))]
    exact raised
  replace ready := now.ready ready step still fun z mem => .inl (by
    rw [List.mem_singleton] at mem
    exact mem ▸ scratch_calls (by region))
  replace now := now.step (y := some b.header.hash) step still .refl view parts fun h some => by
    obtain rfl : b.header.hash = h := by simpa using some
    exact site.header ▸ best
  have q18 := (kept 18 (by decide)).trans w18
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w10 w11 w18 below kept top step still view best over mine apartF pointGap low
  rw [Nat.add_zero] at now
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 9014#64 := by subst regs'; rfl
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by subst regs'; clear q18; rv_keeps)
  clear regs' q18
  refine leads_endBench .now tools regs now ready (by rw [w1]; decide) trivial ?_
  clear regs now ready
  rintro q mid regs kept - stores now ready
  have q18 := (kept 18 (by decide)).trans w18
  replace value : readLE mid (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  replace raised : Raised (readLE mid (r 13 + 88#64) 4) := by
    rw [read_copied (changes_copy stores (List.forall_mem_singleton.mpr
      ((markGap.symm.mono (show Part (r 2 - 19504#64, 16384) (connectStack r) by
        region)).mono_right markPart)))]
    exact raised
  rw [w1]
  clear w1 w18 stores kept
  have pointer := now.pointer
  have object := now.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have counters := site.counters
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have countersMark := site.counted
  have u2 := regs.u2
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun last => Changes [(n + 1736#64, 8)] mid last) (by region) ?_
  intro last stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 9040#64 := by subst regs'; rfl
  have accept : w 10 = 16#64 ∧ w 11 = 1#64 := by subst regs'; exact ⟨rfl, rfl⟩
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  have w24 : w 24 = r 11 := by
    have u24 := regs.u24
    subst regs'
    rv_fact
  replace regs : CleanupRegs r w := regs.cleanup.after (by
    subst regs'
    clear u2 q18
    rv_keeps)
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace value : readLE last (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  replace raised : Raised (readLE last (r 13 + 88#64) 4) := by
    rw [read_copied (changes_copy stores (List.forall_mem_singleton.mpr
      ((countersMark.mono (show Part (n + 1736#64, 8) (n + 1696#64, 64) by
        region)).mono_right markPart)))]
    exact raised
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inr (by region)))
  clear regs' u2 pointer object stores still counters away manager managerFixed q18
  refine leads_closeBench .accept tools regs now ready (by rw [w1]; decide) accept ?_
  clear regs now ready
  rintro q after regs kept quiet stores now ready
  replace value : readLE after (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  replace raised : Raised (readLE after (r 13 + 88#64) 4) := by
    rw [read_copied (changes_copy stores (List.forall_mem_singleton.mpr
      ((markGap.symm.mono (show Part (r 2 - 19504#64, 16384) (connectStack r) by
        region)).mono_right markPart)))]
    exact raised
  have q10 := quiet rfl
  have q18 := (kept 18 (by decide)).trans w18
  have u24 := (kept 24 (by decide)).trans w24
  rw [w1]
  clear w1 kept quiet accept w18 w24 stores
  have u2 := regs.u2
  have txs := ready.txs.header.shown
  have stop := now.saved.stop
  have vectorEnd := now.saved.vectorEnd
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  rv_run code'
  have same : readLE after (r 2 - 2192#64) 8 = readLE after (r 2 - 2944#64) 8 :=
    vectorEnd.trans stop.symm
  have still : readLE after (r 2 - 2944#64) 8 = o.data + BitVec.ofNat 64 (296 * o.count) := stop
  have addr : r 2 + 18446744073709548672#64 = r 2 - 2944#64 := by bv_decide
  rw [addr, ← still, restore_word]
  refine .done ⟨rfl, ⟨?_, ?_⟩, ⟨⟨?_, value⟩, ready, raised⟩, F', now⟩
  · dsimp only
    rv_fact
  · dsimp only
    have := regs.kept
    clear u2 u24
    rv_keeps
  · dsimp only
    rv_fact

end BtcLean.Impl.ISA.RV64.Chain
