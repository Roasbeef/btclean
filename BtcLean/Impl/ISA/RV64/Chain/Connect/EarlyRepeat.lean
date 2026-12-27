import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyHeld
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.EntryHash
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Overload
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.SameBytes

/-!
# Does `ConnectBlock` look for old outputs?

BIP30 forbids a transaction whose outputs are already in the set. The function skips the check for
two old blocks, and for the blocks on top of the block with the hash from BIP34, up to a height.

Checked claims:

* `connectLimit`: the height decides when one of the exceptions applies.
* `connectAsk`: the function asks whether the block is one of the two old blocks, and for the entry
  at the height of BIP34.
* `connectFork`: the function compares the hash of this entry with the hash from BIP34.
* `connectRepeat`: from the answers it decides whether to search.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ancestorHeaders)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {spent : Nat} {m heap : Memory}

/-- The function goes to the search for old outputs, or it skips it. -/
def Decided (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (x : Option Hash256) (spent : Nat) (enforced : Prop) (out : State) : Prop :=
  EarlyAt site lib cell x 934#64 spent [] (EarlyHeld r c b.header.hash) out ∧ enforced ∨
    EarlyAt site lib cell x 1202#64 spent [] (fun u heap => EarlyHeld r c b.header.hash u heap ∧
      u 14 = BitVec.ofNat 64 rest.length) out ∧ ¬enforced

set_option maxRecDepth 65536 in
/-- One of the exceptions applies. The function searches from a height on. -/
theorem connectLimit {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (held : EarlyHeld r c b.header.hash u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 5146#64, u, heap⟩
      (Decided site lib cell x spent
        (ChainParams.mainnet.bip34ImpliesBip30Limit ≤ rest.length)) := by
  obtain ⟨entry, -⟩ := site.branch.frozen now.state.over.same
  have small := entry.small
  have height := entry.height
  obtain ⟨links, -⟩ := entry.links
  rw [← site.tip] at links height
  obtain ⟨-, -, -, u26, -⟩ := id regs
  have code' := connectLimits_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [narrow_ofNat, signed_small small]
  have order : (BitVec.ofNat 64 rest.length).toInt ≤ 1983701 ↔
      ¬ChainParams.mainnet.bip34ImpliesBip30Limit ≤ rest.length := by
    rw [toInt_small (by omega)]
    change _ ↔ ¬1983702 ≤ rest.length
    omega
  have finish (w : Nat → Word) (kept : Keeps [2, 3, 4, 9, 21, 22, 24, 26] w u) :
      EarlyRegs r w ∧ EarlyHeld r c b.header.hash w heap :=
    ⟨regs.after fun k mem => kept k (by revert k; decide),
      held.turn (kept 21 (by decide)) (kept 22 (by decide))⟩
  clear small height
  refine leads_branch (fun below => ?_) fun above => ?_
  · rv_run code'
    refine name_regs fun w regs' => ?_
    obtain ⟨regs, held⟩ := finish w (by
      subst regs'
      clear u26
      rv_keeps)
    exact .done (.inr ⟨⟨rfl, regs, ⟨held, by subst regs'; rfl⟩, F', now⟩, order.1 below⟩)
  · rv_run code'
    refine name_regs fun w regs' => ?_
    obtain ⟨regs, held⟩ := finish w (by
      subst regs'
      clear u26
      rv_keeps)
    exact .done (.inl ⟨⟨rfl, regs, held, F', now⟩, not_not.mp fun no => above (order.2 no)⟩)

/-- The block is one of the two old blocks. -/
abbrev OldBlock (rest : Branch) (b : BtcLean.Block) : Prop :=
  ChainParams.mainnet.IsBip30Repeat rest.length b.header.hash

/-- The entry at the height of BIP34, or the null pointer. -/
def forkEntry (rest : Branch) : Word :=
  if ChainParams.mainnet.bip34Height < rest.length then
    (rest.below ChainParams.mainnet.bip34Height).tip else 0#64

set_option maxRecDepth 65536 in
/-- The function asks the two questions. -/
theorem connectAsk (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : EarlyRegs r u)
    (held : EarlyHeld r c b.header.hash u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 862#64, u, heap⟩
      (EarlyAt site lib cell x 888#64 spent [] fun u heap => EarlyHeld r c b.header.hash u heap ∧
        u 8 = (if OldBlock rest b then 1#64 else 0#64) ∧ u 10 = forkEntry rest) := by
  have stack := site.stack
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 868#64 := by subst regs'; rfl
  have w10 : w 10 = e.1 := by
    subst regs'
    exact regs.u26.trans site.tip
  replace held : EarlyHeld r c b.header.hash w heap := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    rv_keeps)
  clear regs'
  have below : w 2 - 4256#64 = r 2 - 7376#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_isBip30Repeat (r := w) now.state.saved.host now.state.saved.code
    (site.repeats.frozen now.state.over.same) (by rw [w1]; decide) (by rw [below]; region)
    (w10 ▸ (site.branch.frozen now.state.over.same).1)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, below, site.header]
  intro q mid top kept stores answer still
  obtain ⟨regs, held, now⟩ := now.returned regs held top kept stores still (by
    simpa using .inl (by region))
  clear call w1 w10 below top kept stores still
  obtain ⟨entry, others⟩ := site.branch.frozen now.state.over.same
  have link := entry.previous
  obtain ⟨links, -⟩ := entry.links
  rw [← site.tip] at links link
  have live : rest.tip ≠ 0#64 := others.live now.state.saved.host site.some
  have params := held.2.1.params
  have rules := site.rules.frozen now.state.over.same
  obtain ⟨⟨given, givenFixed⟩, height⟩ := And.intro rules.given rules.height
  replace height : readLE mid (c + 88#64) 4 = 227931#64 := height
  obtain ⟨u2, -, -, u26, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 888#64 := by subst regs'; rfl
  have w8 : w 8 = if OldBlock rest b then 1#64 else 0#64 := by
    subst regs'
    rfl
  have w10 : w 10 = rest.tip := by subst regs'; rv_fact
  have w11 : w 11 = BitVec.ofNat 64 ChainParams.mainnet.bip34Height := by
    subst regs'
    rfl
  replace held : EarlyHeld r c b.header.hash w mid := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u26
    rv_keeps)
  clear regs' u2 u26
  have below : w 2 - 32#64 = r 2 - 3152#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_ancestorOf now.state.saved.host now.state.saved.headers
    (tools.indexes.frozen now.state.over.same) (by rw [w1]; decide) (by rw [below]; region) others
    site.some w10 w11 (by decide)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, below]
  intro q₁ out top kept stores found still
  obtain ⟨regs, held, now⟩ := now.returned regs held top kept stores still (by
    simpa using .inl (by region))
  exact .done ⟨rfl, regs, ⟨held, (kept 8 (by decide)).trans w8, found⟩, F', now⟩

/-- The branch below an ancestor has a first entry. -/
theorem BranchAt.ancestor {es : Branch} {h : Nat} (chain : BranchAt p es m) (lt : h < es.length) :
    ∃ f fs, es.below h = f :: fs ∧ BranchAt p (f :: fs) m := by
  have part := chain.below h
  have long := length_below lt
  match es.below h, part, long with
  | f :: fs, part, _ => exact ⟨f, fs, rfl, part⟩

set_option maxRecDepth 65536 in
/-- The function compares the hash of the entry at the height of BIP34. -/
theorem connectFork (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : EarlyRegs r u)
    (held : EarlyHeld r c b.header.hash u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) {f : Word × BlockHeader} {fs : Branch}
    (below : BranchAt p (f :: fs) heap) (u10 : u 10 = f.1) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 894#64, u, heap⟩ fun out =>
      EarlyAt site lib cell x 934#64 spent [] (EarlyHeld r c b.header.hash) out ∧
          f.2.hash ≠ ChainParams.mainnet.bip34Hash ∨
        EarlyAt site lib cell x 5146#64 spent [] (EarlyHeld r c b.header.hash) out ∧
          f.2.hash = ChainParams.mainnet.bip34Hash := by
  have stack := site.stack
  obtain ⟨links, -⟩ := below.1.links
  have live : f.1 ≠ 0#64 := now.state.saved.host.live (by region)
  obtain ⟨h, pointer, text⟩ := below.1.hash
  have size (y : Hash256) : y.bytes.length = 32 := y.length_val
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 908#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 2008#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 2008#64 := by subst regs'; rv_fact
  have w11 : w 11 = h := by subst regs'; rv_fact
  replace held : EarlyHeld r c b.header.hash w heap := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u10
    rv_keeps)
  clear regs' u2 u10 pointer live links
  have low : w 2 - 4144#64 = r 2 - 7264#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_entryHash (r := w) now.state.saved.host now.state.saved.links
    (by rw [w1]; decide) (by rw [low]; region) (w11 ▸ text) (size _) (by rw [w10]; region)
    (by rw [low, w10]; region)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, w10, low]
  rintro q mid top kept stores ⟨-, hash⟩ still
  obtain ⟨regs, held, now⟩ := now.returned regs held top kept stores still (by
    rv_each ⟨.inr (by region), .inl (by region)⟩)
  have q8 := (kept 8 (by decide)).trans w8
  clear call w1 w8 w10 w11 low top kept stores still text below
  have params := held.2.1.params
  have rules := site.rules.frozen now.state.over.same
  obtain ⟨⟨given, givenFixed⟩, other⟩ := And.intro rules.given rules.hash
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 928#64 := by subst regs'; rfl
  have w10 : w 10 = r 2 - 2008#64 := by subst regs'; rv_fact
  have w11 : w 11 = c + 92#64 := by subst regs'; rv_fact
  have w12 : w 12 = BitVec.ofNat 64 32 := by subst regs'; rfl
  replace held : EarlyHeld r c b.header.hash w mid := by subst regs'; exact held.turn rfl rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 q8
    rv_keeps)
  clear regs' u2 q8 params
  have low : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_order (r := w) (m := mid) (n := 32) (al := 8) (be := 4) tools.moves
    (by rw [w1]; decide) (by rw [low]; region) w12 (by decide) (by rw [w10]; region)
    (by rw [w11]; region) (by rw [low, w10]; region) (by rw [low, w11]; region)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, w10, w11, low]
  intro q out top kept stores order still
  have same := order_zero order hash other (size _) (size _)
  obtain ⟨regs, held, now⟩ := now.returned regs held top kept stores still (by
    simpa using .inl (by region))
  clear call w1 w10 w11 w12 low top kept stores order still given hash other
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code'
    exact .done (.inr ⟨⟨rfl, regs, held, F', now⟩, Subtype.ext (same.1 yes)⟩)
  · exact .done (.inl ⟨⟨rfl, regs, held, F', now⟩, fun eq => no (same.2 (eq ▸ rfl))⟩)

set_option maxRecDepth 65536 in
/-- The function searches for old outputs exactly if BIP30 is enforced. -/
theorem connectRepeat (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : EarlyRegs r u)
    (held : EarlyHeld r c b.header.hash u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 862#64, u, heap⟩
      (Decided site lib cell x spent (ChainParams.mainnet.Bip30Enforced s.headers b.header)) := by
  refine (connectAsk site tools regs held now).bind ?_
  clear regs held now
  rintro ⟨pc, w, mid⟩ ⟨rfl, regs, ⟨held, w8, w10⟩, F'', now⟩
  have code' : Loaded p connectRepeats mid :=
    connectRepeats_loaded (now.state.saved.code .connectBlock)
  change w 8 = _ at w8
  change w 10 = _ at w10
  have enforced : ChainParams.mainnet.Bip30Enforced s.headers b.header ↔ ¬OldBlock rest b ∧
      ¬(ChainParams.mainnet.bip34Height < rest.length ∧
        ((rest.below ChainParams.mainnet.bip34Height).head?.map fun f => f.2.hash) =
          some ChainParams.mainnet.bip34Hash) ∨
      ChainParams.mainnet.bip34ImpliesBip30Limit ≤ rest.length := by
    have size : s.headers.length = rest.length := by
      rw [← site.chain, Branch.headers, List.length_map]
    unfold ChainParams.Bip30Enforced
    rw [size, ← site.chain, ← headers_below, Branch.headers, List.head?_map, Option.map_map]
    rfl
  rw [enforced]
  clear enforced
  by_cases old : OldBlock rest b
  · rw [ite_eq_left old] at w8
    rv_run code'
    rv_run code'
    refine (connectLimit regs held now).mono ?_
    rintro out (⟨done, high⟩ | ⟨done, low⟩)
    · exact .inl ⟨done, .inr high⟩
    · exact .inr ⟨done, fun yes => yes.elim (fun both => both.1 old) low⟩
  rw [ite_eq_right old] at w8
  rv_run code'
  clear code'
  by_cases lt : ChainParams.mainnet.bip34Height < rest.length
  · obtain ⟨f, fs, eq, part⟩ := (site.branch.frozen now.state.over.same).2.ancestor lt
    rw [forkEntry, ite_eq_left lt, eq] at w10
    rw [eq]
    refine (connectFork site tools regs held now part w10).bind ?_
    rintro ⟨pc, q, out⟩ (⟨done, other⟩ | ⟨⟨rfl, regs, held, F₁, now⟩, same⟩)
    · exact .done (.inl ⟨done, .inl ⟨old, fun both => other (Option.some.inj both.2)⟩⟩)
    · refine (connectLimit regs held now).mono ?_
      rintro out (⟨done, high⟩ | ⟨done, low⟩)
      · exact .inl ⟨done, .inr high⟩
      · exact .inr ⟨done, fun yes => yes.elim (fun both => both.2 ⟨lt, congrArg some same⟩) low⟩
  · rw [forkEntry, ite_eq_right lt] at w10
    have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
    change Leads p lib ⟨3049020#64, w, mid⟩ _
    rv_run code'
    exact .done (.inl ⟨⟨rfl, regs, held, F'', now⟩, .inl ⟨old, fun both => lt both.1⟩⟩)

end BtcLean.Impl.ISA.RV64.Chain
