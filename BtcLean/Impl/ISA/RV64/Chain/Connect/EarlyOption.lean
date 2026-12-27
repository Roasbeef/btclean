import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyAssumed
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFrame
import BtcLean.Impl.ISA.RV64.Chain.SameBytes

/-!
# The option for scripts at the start of `ConnectBlock`

The genesis block gets a special treatment, which is outside this proof. For other blocks the
function decides whether it checks the scripts.

Checked claims:

* `connectGenesis`: the function counts the block and sees that it is not the genesis block.
* `connectOption`: it decides to check the scripts, and measures the time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {spent : Nat} {m heap : Memory}

/-- The pointer to the manager keeps its value. -/
theorem EarlyOpen.pointer {site : ConnectSite B K r pow s b e rest n c t F m}
    (now : EarlyOpen site lib cell x spent F' [] heap) : readLE heap (r 10 + 80#64) 8 = n := by
  have := site.pointer
  have := fixed_copy now.state.over.same site.manager.2
  rv_fact

set_option maxRecDepth 65536 in
/-- The block is not the genesis block. -/
theorem connectGenesis (tools : EarlyTools B lib m)
    {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (idle : u 21 = u 22) (frame : EarlyFrame r c b.header.hash heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 634#64, u, heap⟩
      (EarlyAt site lib cell x 702#64 spent [] fun u heap =>
        (u 21 = u 22 ∧ u 8 = n) ∧ EarlyFrame r c b.header.hash heap) := by
  have stack := site.stack
  have object := now.state.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have pointer := now.pointer
  have counters := site.counters
  have rules := site.rules.frozen now.state.over.same
  obtain ⟨⟨given, givenFixed⟩, genesis⟩ := And.intro rules.given rules.genesis
  have params := frame.params
  have place := frame.place
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 3064#64, 8), (n + 1752#64, 8)] heap mid)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 666#64 := by subst regs'; rfl
  have w8 : w 8 = n := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 2104#64 := by subst regs'; rv_fact
  have w11 : w 11 = c := by subst regs'; rv_fact
  have w12 : w 12 = BitVec.ofNat 64 32 := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2 object pointer params place
  have still := changes_frozen (p := p) stores (by rv_each ⟨by region, by region⟩)
  have through := now.state.stores stores still (by
    rv_each ⟨early_slots (by region), early_outside (z := (n + 1696#64, 64)) (by simp)
      (by region)⟩)
  replace frame : EarlyFrame r c b.header.hash mid := frame.after now.state through.1 (by
    unfold earlyFrame
    rv_each ⟨.inl ⟨by region, by region, by region, by region⟩,
      .inr ⟨_, .head _, by region⟩⟩)
  replace now := now.stores stores still (by
    rv_each ⟨early_slots (by region), early_outside (.head _) (by region)⟩)
  replace genesis := (site.rules.frozen now.state.over.same).genesis
  clear through stores still
  have size (y : Hash256) : y.bytes.length = 32 := y.length_val
  have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_order (r := w) (m := mid) (n := 32) (al := 8) (be := 8) tools.moves
    (by rw [w1]; decide) (by rw [below]; region) w12 (by decide) (by rw [w10]; region)
    (by rw [w11]; region) (by rw [below, w10]; region) (by rw [below, w11]; region)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, w10, w11, below]
  intro q out top kept stores order still
  have other : q 10 ≠ 0#64 := fun zero =>
    site.other (Subtype.ext ((order_zero order frame.hash genesis (size _) (size _)).1 zero))
  have parts : ∀ z ∈ [(r 2 - 7216#64, 4096)], Early r [(n + 1696#64, 64)] z := by
    simpa using early_calls (by region)
  replace frame : EarlyFrame r c b.header.hash out := frame.after now.state
    (now.state.stores stores still fun z mem => early_wide (parts z mem)).1 (by
      unfold earlyFrame
      rv_each .inl ⟨by region, by region, by region, by region⟩)
  replace now := now.stores stores still parts
  replace idle : q 21 = q 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  replace regs := regs.after (w := q) (by rv_keeps)
  have q8 : q 8 = n := (kept 8 (by decide)).trans w8
  clear call w1 w8 w10 w11 w12 below kept top parts stores order still genesis given
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun zero => absurd zero other) fun _ => ?_
  exact .done ⟨rfl, regs, ⟨⟨idle, q8⟩, frame⟩, F', now⟩

/-- The option to check the scripts is on. -/
def ScriptsOn (r : Nat → Word) (heap : Memory) : Prop := readLE heap (r 2 - 3000#64) 8 = 1#64

set_option maxRecDepth 65536 in
/-- The function decides to check the scripts. Then it measures the time. The log does not want the
result. -/
theorem connectOption (tools : EarlyTools B lib m)
    {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (idle : u 21 = u 22) (u8 : u 8 = n) (frame : EarlyFrame r c b.header.hash heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 702#64, u, heap⟩
      (EarlyAt site lib cell x 862#64 spent [] fun u heap =>
        u 21 = u 22 ∧ EarlyFrame r c b.header.hash heap ∧ ScriptsOn r heap) := by
  have stack := site.stack
  have node := site.node.frozen now.state.over.same
  refine (connectAssumed now.state.saved.code node u8).bind ?_
  rintro ⟨pc, w, mid⟩ ⟨at_, same, kept⟩
  dsimp only at at_ same kept
  subst at_ same
  replace idle : w 21 = w 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  replace regs := regs.after fun k mem => kept k (by revert k; decide)
  clear kept u8 node
  have result := frame.result
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 3000#64, 8)] mid out ∧ ScriptsOn r out)
    ⟨by region, by unfold ScriptsOn; rv_fact⟩ ?_
  rintro mid₁ ⟨stores, on⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 814#64 := by subst regs'; rfl
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2 result
  replace frame := frame.changes stores (by
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩)
  replace now := now.stores stores (changes_frozen stores (by simpa using by region)) (by
    simpa using early_locals (by region))
  refine leads_earlyBench .now tools regs now (by rw [w1]; decide) trivial ?_
  rintro q mid₂ regs₁ kept - stores₁ still now
  replace on : ScriptsOn r mid₂ := by
    unfold ScriptsOn at on ⊢
    rv_fact
  replace frame := frame.changes stores₁ (by
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩)
  replace idle : q 21 = q 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  rw [w1]
  clear w1 kept stores stores₁ still regs
  have object := now.state.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have pointer := now.pointer
  have counters := site.counters
  obtain ⟨u2, -, -, -, -⟩ := id regs₁
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(n + 1696#64, 8)] mid₂ out) (by region) ?_
  intro mid₃ stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 844#64 := by subst regs'; rfl
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs₁ : EarlyRegs r w := regs₁.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2 object pointer
  replace on : ScriptsOn r mid₃ := by
    unfold ScriptsOn at on ⊢
    rv_fact
  replace frame := frame.changes stores (by
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩)
  replace now := now.stores stores (changes_frozen stores (by simpa using by region)) (by
    simpa using early_outside (.head _) (by region))
  clear stores
  refine leads_earlyBench .log tools regs₁ now (by rw [w1]; decide) trivial ?_
  rintro q₁ mid₄ regs kept - stores₁ still now
  replace on : ScriptsOn r mid₄ := by
    unfold ScriptsOn at on ⊢
    rv_fact
  replace frame := frame.changes stores₁ (by
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩)
  replace idle : q₁ 21 = q₁ 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  rw [w1]
  clear w1 kept stores₁ still regs₁
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 856#64 := by subst regs'; rfl
  have level : BenchCall.level.Arguments w := by subst regs'; exact ⟨by rv_fact, by rv_fact⟩
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    rv_keeps)
  clear regs'
  refine leads_earlyBench .level tools regs now (by rw [w1]; decide) level ?_
  rintro q₂ out regs₁ kept quiet stores still now
  have q10 := quiet rfl
  replace on : ScriptsOn r out := by
    unfold ScriptsOn at on ⊢
    rv_fact
  replace frame := frame.changes stores (by
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩)
  replace idle : q₂ 21 = q₂ 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  rw [w1]
  clear w1 kept stores still regs quiet
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  exact .done ⟨rfl, regs₁, ⟨idle, frame, on⟩, F', now⟩

end BtcLean.Impl.ISA.RV64.Chain
