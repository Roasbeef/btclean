import BtcLean.Impl.ISA.RV64.Chain.Connect.EndUndo

/-!
# `ConnectBlock` raises the status of the entry

After the undo data is written, the entry of the block gets the level for checked scripts, unless
it has a failed flag or the level already. A changed entry goes into the set of the entries that
the node writes to its index later.

Checked claims:

* `endStatus`: after this step the entry is raised, or it has a failed flag.
* `endInsert`: the insert into the set of changed entries keeps the status.
* `EndOpen.forget`: the memory without the claim about the best block.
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


/-- The status word of an entry has a failed flag, or at least the level for checked scripts. -/
def Raised (w : Word) : Prop := w &&& 96#64 ≠ 0#64 ∨ 4 < (w &&& 7#64).toNat

private theorem read_stored (m : Memory) (a v : Word) :
    readLE (Btcd.RiscV.storeLE 4 m a v) a 4 = BitVec.setWidth 64 (BitVec.setWidth 32 v) := by
  have byte (k : Nat) (small : k < 4) :
      Btcd.RiscV.storeLE 4 m a v (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).truncate 8 := by
    have off : (a + BitVec.ofNat 64 k - a).toNat = k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [BitVec.toNat_ofNat]
      omega
    unfold Btcd.RiscV.storeLE
    dsimp only
    rw [off, ite_eq_left small]
  simp only [readLE]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
  bv_decide

/-- The memory without the claim about the best block. -/
theorem EndOpen.forget (now : EndOpen site lib cell x coins spent F' o len heap) :
    EndOpen site lib cell none coins spent F' o len heap :=
  ⟨now.saved, now.memory, now.caches, by simp⟩

/-- The function has the answer true, and the entry of the block is raised. -/
def AtRaised (site : ConnectSite B K r pow s b e rest n c t F m) (q : Nat → Word) (out : Memory) :
    Prop :=
  AtCleanup site 1#64 q out ∧ BlockReady p H pow b (r 11) (r 12) c out ∧
    Raised (readLE out (r 13 + 88#64) 4)

set_option maxRecDepth 65536 in
/-- The function adds the raised entry to the set of changed entries. -/
theorem endInsert {total : Nat} {fails : Prop}
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails)
    (regs : EarlyRegs r u) (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + V.cost ≤ total)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (here : AtCleanup site 1#64 u heap)
    (raised : Raised (readLE heap (r 13 + 88#64) 4)) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 8928#64, u, heap⟩
      (EndAt site lib cell none coins (spent + V.cost) o len 8980#64 (AtRaised site)) := by
  obtain ⟨u18, value⟩ := here
  have stack := site.stack
  have u2 := regs.u2
  have object := now.saved.object
  have index := now.saved.index
  have pointer := site.files.first now.memory.over.same 8 (by decide)
  obtain ⟨files, filesFixed⟩ := site.files
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 8960#64 := by subst regs'; rfl
  have w10 : w 10 = readLE m (r 10 + 72#64) 8 + 120#64 := by subst regs'; rfl
  have w11 : w 11 = r 2 - 2920#64 := by
    subst regs'
    change 24#64 + (r 2 + 18446744073709548672#64) = r 2 - 2920#64
    bv_decide
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  have w20 : w 20 = 4096#64 := by subst regs'; rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u18
    rv_keeps)
  clear regs' u2 u18 object pointer files filesFixed
  have below : w 2 - 4272#64 = r 2 - 7392#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 7392#64, 4272) (connectStack r) := by region
  have slot : Part (r 2 - 2920#64, 8) (connectStack r) := by region
  have over := now.memory.over
  have mine := over.mine _ (.head _)
  have apartF : ∀ f ∈ F', Apart f (connectStack r) := fun f mem =>
    over.away _ (.head _) f (List.mem_append_left _ mem)
  have parts : ∀ q ∈ [(r 2 - 7392#64, 4272)], EndPlace r n q :=
    List.forall_mem_singleton.mpr (end_calls (by region))
  have call := store.marks (r := w) (coins := coins) (F := F') over.same (by rw [w1]; decide) w10
    (by rw [below]; region) (by rw [below]; exact taken_part mine low)
    (by rw [below]; exact fun f mem => (apartF f mem).mono_right low)
    (by rw [w11]; exact (show Owned p.readable p.writable 8 (r 2 - 2920#64, 8) by region).toShown)
    (by rw [w11]; exact taken_part mine slot) (by rw [w11]; exact index.trans site.tip)
    (by
      rw [w11, below]
      exact List.forall_mem_append.mpr ⟨fun f mem => (apartF f mem).mono_right slot,
        List.forall_mem_singleton.mpr (by region)⟩) over.view (over.room all few)
  refine leads_handed call now.saved.host.keep ?_
  rw [below, w1]
  rintro q out top kept - ⟨step, ⟨F'', grown, view⟩⟩ still
  have ready := now.ready ready step still fun q mem => .inl (by
    rw [List.mem_singleton] at mem
    exact mem ▸ scratch_calls (by region))
  have markPart : Part (r 13 + 88#64, 4) (r 13 + 84#64, 8) := by region
  have marked : (r 13 + 84#64, 8) ∈ connectOutside r n := by simp
  have wide : (r 13 + 84#64, 8) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ marked)
  have word : Copy heap out (r 13 + 88#64) (r 13 + 88#64) 4 :=
    step.copy (taken_part (over.mine _ wide) markPart)
      (List.forall_mem_append.mpr ⟨fun f mem =>
        (over.away _ wide f (List.mem_append_left _ mem)).mono_right markPart,
        List.forall_mem_singleton.mpr
          (((site.gaps _ marked).1.symm.mono low).mono_right markPart)⟩)
  replace raised : Raised (readLE out (r 13 + 88#64) 4) := by rw [read_copied word]; exact raised
  replace value : readLE out (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (step.copy (a := r 2 - 3080#64) (n := 8) (taken_part mine
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region))
      (List.forall_mem_append.mpr ⟨fun f mem => (apartF f mem).mono_right
          (show Part (r 2 - 3080#64, 8) (connectStack r) by region),
        List.forall_mem_singleton.mpr
          (show Apart (r 2 - 7392#64, 4272) (r 2 - 3080#64, 8) by region)⟩))).trans value
  replace now := now.step (y := none) step still grown view parts (by simp)
  have q18 := (kept 18 (by decide)).trans w18
  have q20 := (kept 20 (by decide)).trans w20
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w10 w11 w18 w20 below kept top step grown view still over mine apartF word
  have u2 := regs.u2
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code' 178
  refine leads_pause (known := fun last => Changes [(r 2 - 2368#64, 16)] out last)
    (by region) ?_
  intro last stores
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have local_ : ∃ z ∈ connectScratch r, Part (r 2 - 2368#64, 16) z := scratch_locals (by region)
  replace value : readLE last (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  replace raised : Raised (readLE last (r 13 + 88#64) 4) := by
    rw [read_copied (changes_copy stores (List.forall_mem_singleton.mpr
      (((site.gaps _ marked).1.symm.mono (show Part (r 2 - 2368#64, 16) (connectStack r) by
        region)).mono_right markPart)))]
    exact raised
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl local_))
  exact .done ⟨rfl, regs.after (by clear u2 q18 q20; rv_keeps),
    ⟨⟨q18, value⟩, ready, raised⟩, F'', now⟩

set_option maxRecDepth 65536 in
/-- The function adds the time of the write to a counter and raises the status of the entry. -/
theorem endStatus {total : Nat} (tools : EarlyTools B lib m)
    {fails : Prop}
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails) (regs : EarlyRegs r u)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + V.cost ≤ total)
    (now : EndOpen site lib cell x coins spent F' o len heap) (here : AtWritten site u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 8860#64, u, heap⟩ fun v =>
      ∃ spent', spent' ≤ spent + V.cost ∧
        EndAt site lib cell none coins spent' o len 8980#64 (AtRaised site) v := by
  obtain ⟨u19, ⟨u18, value⟩, ready⟩ := here
  have stack := site.stack
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 8868#64 := by subst regs'; rfl
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 10 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by subst regs'; rv_keeps)
  clear regs' u18 u19
  refine leads_endBench .now tools regs now ready (by rw [w1]; decide) trivial ?_
  clear regs now ready
  rintro q mid regs kept - stores now ready
  have q18 := (kept 18 (by decide)).trans w18
  have q19 := (kept 19 (by decide)).trans w19
  replace value : readLE mid (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  rw [w1]
  clear w1 w18 w19 stores kept
  have pointer := now.pointer
  obtain ⟨manager, managerFixed⟩ := site.manager
  have counters := site.counters
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have u2 := regs.u2
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(n + 1728#64, 8)] mid out) (by region) ?_
  intro out stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 8896#64 := by subst regs'; rfl
  have accept : w 10 = 16#64 ∧ w 11 = 1#64 := by subst regs'; exact ⟨rfl, rfl⟩
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 q18 q19
    rv_keeps)
  clear regs' u2 pointer q18 q19
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace value : readLE out (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inr (by region)))
  clear stores still counters away manager managerFixed
  refine leads_endBench .accept tools regs now ready (by rw [w1]; decide) accept ?_
  clear regs now ready
  rintro q last regs kept quiet stores now ready
  have q10 := quiet rfl
  have q18 := (kept 18 (by decide)).trans w18
  replace value : readLE last (r 2 - 3080#64) 8 = 1#64 :=
    (read_copied (changes_copy stores (by simpa using by region))).trans value
  rw [w1]
  clear w1 stores quiet accept kept w18
  have u2 := regs.u2
  have u26 := regs.u26
  have status := site.status
  have marked : (r 13 + 84#64, 8) ∈ connectOutside r n := by simp
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  have markPart : Part (r 13 + 88#64, 4) (r 13 + 84#64, 8) := by region
  have own : Owned p.readable p.writable 4 (r 13 + 88#64, 4) := by region
  rv_run code' 126 178
  have held : H.Owned last (r 13 + 88#64) 4 :=
    taken_part (now.memory.over.mine _ (.tail _ (List.mem_append_right _ marked))) markPart
  refine leads_branch (fun clean => ?_) fun flagged => ?_
  · rv_run code' 126 178
    refine leads_branch (fun high => ?_) fun low => ?_
    · refine .done ⟨spent, Nat.le_add_right _ _, rfl, regs.after ?_,
        ⟨⟨?_, value⟩, ready, .inr ?_⟩, F', now.forget⟩
      · clear u2 u26 q10 q18
        rv_keeps
      · rv_fact
      have same : readLE last (r 13 + 88#64) 4 &&& 7#64 =
          BitVec.signExtend 64 (BitVec.setWidth 32 (readLE last (r 13 + 88#64) 4)) &&& 7#64 := by
        simp only [readLE]
        bv_decide
      exact same ▸ high
    · rv_run code' 126 178
      refine leads_pause (known := fun out => Changes [(r 13 + 88#64, 4)] last out ∧
        Raised (readLE out (r 13 + 88#64) 4)) ⟨by region, .inr ?_⟩ ?_
      · have stored : readLE (Btcd.RiscV.storeLE 4 last (r 13 + 88#64)
            (BitVec.signExtend 64 (BitVec.setWidth 32 (readLE last (r 13 + 88#64) 4)) &&&
              18446744073709551608#64 ||| 5#64)) (r 13 + 88#64) 4 &&& 7#64 = 5#64 := by
          rw [read_stored]
          bv_decide
        rw [stored]
        decide
      rintro out ⟨stores, set⟩
      have still := changes_frozen (p := p) stores (List.forall_mem_singleton.mpr own.write)
      have gap : Apart (r 13 + 88#64, 4) (connectStack r) :=
        (site.gaps _ marked).1.mono markPart
      replace value : readLE out (r 2 - 3080#64) 8 = 1#64 :=
        (read_copied (changes_copy stores (List.forall_mem_singleton.mpr
          (gap.mono_right (show Part (r 2 - 3080#64, 8) (connectStack r) by region))))).trans value
      have parts : ∀ q ∈ [(r 13 + 88#64, 4)], EndPlace r n q :=
        List.forall_mem_singleton.mpr (.inr ⟨_, marked, markPart⟩)
      have step := now.since stores parts
      replace ready := now.ready ready (now.through step still parts) still fun q mem => .inr (by
        rw [List.mem_singleton] at mem
        exact mem ▸ ⟨site.mark.2.mono markPart, site.mark.1.mono markPart⟩)
      replace now := now.stores stores still parts
      refine Leads.mono (endInsert store (regs.after ?_) all few now ready ⟨?_, value⟩ set)
        fun _ reached => ?_
      · clear u2 u26 q10 q18
        rv_keeps
      · rv_fact
      · exact ⟨spent + V.cost, Nat.le_refl _, reached⟩
  · have set : Raised (readLE last (r 13 + 88#64) 4) := by
      refine .inl fun zero => flagged ?_
      revert zero
      simp only [readLE]
      bv_decide
    refine Leads.mono (endInsert store (regs.after (by clear u2 u26 q10 q18; rv_keeps)) all few
      now ready ⟨?_, value⟩ set) fun _ reached => ?_
    · rv_fact
    · exact ⟨spent + V.cost, Nat.le_refl _, reached⟩

end BtcLean.Impl.ISA.RV64.Chain
