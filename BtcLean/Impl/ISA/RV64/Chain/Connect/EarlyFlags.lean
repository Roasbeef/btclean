import BtcLean.Consensus.ConnectContext
import BtcLean.Impl.ISA.RV64.Chain.Connect.HeldBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.SearchBlock
import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags

/-!
# The script flags in `ConnectBlock`

Checked claims:

* `connectMask`: the function stores whether the relative locks count, and it computes the script
  flags.
* `connectTimes`: it stores the flags and updates a counter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent : Nat}
  {m heap : Memory}

/-- The slot that tells whether the relative locks count. -/
def LocksSlot (r : Nat → Word) (C : ConnectContext) (heap : Memory) : Prop :=
  readLE heap (r 2 - 2960#64) 8 = if C.enforce then 1#64 else 0#64

/-- What `ConnectBlock` checks the transactions against. -/
abbrev mainContext (s : ChainState) (b : BtcLean.Block) : ConnectContext :=
  .ofBlock ChainParams.mainnet s b

/-- The word that the function computes for this slot. -/
private theorem lock_word {a h : Nat} (one : a < 2 ^ 31) (two : h < 2 ^ 31) :
    (BitVec.setWidth 32 ((if (BitVec.ofNat 64 a).toInt <
      ((BitVec.setWidth 32 (BitVec.ofNat 64 h)).signExtend 64).toInt then 1#64 else 0#64) ^^^
        1#64)).signExtend 64 = if decide (h ≤ a) then 1#64 else 0#64 := by
  rw [narrow_ofNat, signed_small two, toInt_small (by omega), toInt_small (by omega)]
  by_cases le : h ≤ a
  · rw [ite_eq_right (by omega), ite_eq_left (by simpa using le)]
    rfl
  · rw [ite_eq_left (by omega), ite_eq_right (by simpa using le)]
    rfl

set_option maxRecDepth 65536 in
/-- The function decides about the relative locks and computes the script flags. -/
theorem connectMask (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : EarlyRegs r u) (held : EarlyHeld r c y u heap)
    (u14 : u 14 = BitVec.ofNat 64 rest.length)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1202#64, u, heap⟩
      (EarlyAt site lib cell x 1232#64 spent [] fun u heap => EarlyHeld r c y u heap ∧
        u 8 = r 10 ∧ u 10 = flagArgument (mainContext s b).flags ∧
          LocksSlot r (mainContext s b) heap) := by
  have stack := site.stack
  have object := now.state.saved.object
  have pointer := now.pointer
  obtain ⟨manager, managerFixed⟩ := site.manager
  have node := site.node.frozen now.state.over.same
  obtain ⟨⟨nodeShown, nodeFixed⟩, params⟩ := And.intro node.chain node.params
  have flags := (site.rules.frozen now.state.over.same).flags
  obtain ⟨⟨given, givenFixed⟩, sequence⟩ := And.intro flags.given flags.sequence
  obtain ⟨entry, -⟩ := site.branch.frozen now.state.over.same
  have enforce : (mainContext s b).enforce =
      decide (ChainParams.mainnet.scriptFlags.checkSequenceVerifyHeight ≤ rest.length) := by
    rw [show rest.length = s.headers.length by rw [← site.chain, Branch.headers, List.length_map]]
    rfl
  have flagsAt : (mainContext s b).flags =
      ChainParams.mainnet.scriptFlags.blockScriptFlags rest.length b.header.hash := by
    rw [show rest.length = s.headers.length by rw [← site.chain, Branch.headers, List.length_map]]
    rfl
  obtain ⟨u2, -, -, u26, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [lock_word entry.small flags.small.2.2.1]
  refine leads_pause (known := fun out => Changes [(r 2 - 2960#64, 8)] heap out ∧
    LocksSlot r (mainContext s b) out) ⟨by region, by unfold LocksSlot; rw [enforce]; rv_fact⟩ ?_
  rintro mid ⟨stores, locks⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1232#64 := by subst regs'; rfl
  have w8 : w 8 = r 10 := by subst regs'; rv_fact
  have w10 : w 10 = e.1 := by
    subst regs'
    exact site.tip
  have w11 : w 11 = n := by subst regs'; rv_fact
  replace held : EarlyHeld r c y w heap := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u26 u14
    rv_keeps)
  clear regs' u2 u26 u14 object pointer params sequence
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨-, held, now⟩ := now.spared regs held (q := w) (fun _ _ => rfl) held.1 stores still
    (by simpa using spare_locals (by region))
  clear stores still
  have low : w 2 - 4176#64 = r 2 - 7296#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_blockScriptFlags (r := w) (a := c) (x := e.2) now.state.saved.host
    now.state.saved.code tools.moves (by rw [w1]; decide) (by rw [low]; region)
    (w10 ▸ (site.branch.frozen now.state.over.same).1) (w11 ▸ site.node.chain)
    (w11 ▸ (site.node.frozen now.state.over.same).params)
    (site.rules.frozen now.state.over.same).flags
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, low]
  intro q out top kept stores answer still
  have copy : Copy mid out (r 2 - 2960#64) (r 2 - 2960#64) 8 :=
    changes_copy stores (by simpa using by region)
  obtain ⟨regs, held, now⟩ := now.returned regs held top kept stores still (by
    simpa using .inl (by region))
  exact .done ⟨rfl, regs, ⟨held, (kept 8 (by decide)).trans w8, answer.trans (by
    rw [site.header, flagsAt]), (read_copied copy).trans locks⟩, F', now⟩

/-- The flag word is a small number. -/
theorem flag_word (f : BtcLean.Script.Flags) :
    BitVec.signExtend 64 (Spend.coreFlagWord f) = flagArgument f := by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The frame has the flags. -/
def FlagsSlot (r : Nat → Word) (C : ConnectContext) (heap : Memory) : Prop :=
  readLE heap (r 2 - 3040#64) 8 = flagArgument C.flags

set_option maxRecDepth 65536 in
/-- The function stores the flags and updates a counter. -/
theorem connectTimes (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : EarlyRegs r u) (held : EarlyHeld r c y u heap)
    (u8 : u 8 = r 10) (u10 : u 10 = flagArgument (mainContext s b).flags)
    (locks : LocksSlot r (mainContext s b) heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1232#64, u, heap⟩
      (EarlyAt site lib cell x 1278#64 spent [] fun u heap => EarlyHeld r c y u heap ∧
        FlagsSlot r (mainContext s b) heap ∧ LocksSlot r (mainContext s b) heap) := by
  have stack := site.stack
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [flag_word]
  refine leads_pause (known := fun out => Changes [(r 2 - 3040#64, 8)] heap out ∧
    FlagsSlot r (mainContext s b) out) ⟨by region, by unfold FlagsSlot; rv_fact⟩ ?_
  rintro mid ⟨stores, flags⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1246#64 := by subst regs'; rfl
  have w8 : w 8 = r 10 := by subst regs'; rv_fact
  replace held : EarlyHeld r c y w heap := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u8 u10
    rv_keeps)
  clear regs' u2 u8 u10
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨-, held, now⟩ := now.spared regs held (q := w) (fun _ _ => rfl) held.1 stores still
    (by simpa using spare_options (by region))
  replace locks : LocksSlot r (mainContext s b) mid := by
    unfold LocksSlot at locks ⊢
    rw [← locks]
    exact read_copied (changes_copy stores (by simpa using by region))
  clear stores still
  refine leads_heldBench .now tools regs held now (by rw [w1]; decide) trivial ?_
  clear regs held now
  rintro q mid₂ regs held kept - stores now
  replace flags : FlagsSlot r (mainContext s b) mid₂ :=
    (read_copied (changes_copy stores (by simpa using by region))).trans flags
  replace locks : LocksSlot r (mainContext s b) mid₂ :=
    (read_copied (changes_copy stores (by simpa using by region))).trans locks
  have q8 := (kept 8 (by decide)).trans w8
  rw [w1]
  clear w1 w8 kept stores
  have pointer := now.pointer
  obtain ⟨manager, managerFixed⟩ := site.manager
  have counters := site.counters
  have away : Apart (n + 1696#64, 64) (connectStack r) :=
    (site.gaps (n + 1696#64, 64) (by simp)).1
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 2936#64, 8), (n + 1704#64, 8)] mid₂ out)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1272#64 := by subst regs'; rfl
  have accept : w 10 = 16#64 ∧ w 11 = 1#64 := by subst regs'; exact ⟨rfl, rfl⟩
  replace held : EarlyHeld r c y w mid₂ := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 q8
    rv_keeps)
  clear regs' u2 q8 pointer
  have still := changes_frozen (p := p) stores (by rv_each ⟨by region, by region⟩)
  replace flags : FlagsSlot r (mainContext s b) mid :=
    (read_copied (changes_copy stores (by rv_each ⟨by region, by region⟩))).trans flags
  replace locks : LocksSlot r (mainContext s b) mid :=
    (read_copied (changes_copy stores (by rv_each ⟨by region, by region⟩))).trans locks
  obtain ⟨-, held, now⟩ := now.spared regs held (q := w) (fun _ _ => rfl) held.1 stores still
    (by rv_each ⟨spare_locals (by region), spare_counters site (by region)⟩)
  clear stores still counters away
  refine leads_heldBench .accept tools regs held now (by rw [w1]; decide) accept ?_
  clear regs held now
  rintro q₁ out regs held kept quiet stores now
  have q10 := quiet rfl
  replace flags : FlagsSlot r (mainContext s b) out :=
    (read_copied (changes_copy stores (by simpa using by region))).trans flags
  replace locks : LocksSlot r (mainContext s b) out :=
    (read_copied (changes_copy stores (by simpa using by region))).trans locks
  rw [w1]
  clear w1 kept stores quiet accept
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code' 416
  exact .done ⟨rfl, regs, ⟨held, flags, locks⟩, F', now⟩

end BtcLean.Impl.ISA.RV64.Chain
