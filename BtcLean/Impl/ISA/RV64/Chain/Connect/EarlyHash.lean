import BtcLean.Impl.ISA.RV64.Chain.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyReady
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.SameBytes

/-!
# The hash of the block at the start of `ConnectBlock`

The function computes the hash of the block and asserts that the entry in the index has this hash.

Checked claims:

* `connectHash`: the hash is on the stack, and the assertion holds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F : List (Word × Nat)} {m mid heap : Memory}

/-- The hash of the block in the frame, with the pointer to it. -/
def HashShown (r : Nat → Word) (b : BtcLean.Block) (heap : Memory) : Prop :=
  Spells (r 2 - 2104#64) b.header.hash.bytes heap ∧
    readLE heap (r 2 - 3008#64) 8 = r 2 - 2104#64

private theorem guard_place (x : Word) :
    2824#64 + (x + 18446744073709548672#64) = x - 120#64 := by bv_omega

set_option maxRecDepth 65536 in
/-- The function computes the hash of the block. -/
theorem connectHash (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (coins : Linked p CoreCoinsRV64.image m) (headerCode : HeaderCode p m)
    (links : Linked p CoreLinksRV64.image m) (grows : Linked p CoreHeightsRV64.image m)
    (tools : EarlyTools B lib m) (site : ConnectSite B K r pow s b e rest n c t F m) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩
      (EarlyAt V lib cell r K (connectOutside r n) F m s.utxos 164#64 0 [] fun _ heap =>
        HashShown r b heap ∧ BlockReady p H pow b (r 11) (r 12) c heap) := by
  have stack := site.stack
  have live : r 13 ≠ 0#64 := by
    rw [site.tip]
    exact host.live (by have := site.branch.1.links.1; region)
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := connectOpens_loaded (code .connectBlock)
  rv_run code' 84
  refine leads_known (known := fun q => q 2 = r 2 - 3120#64 ∧ q 8 = r 2 - 4208#64 ∧
    q 9 = r 2 - 120#64 ∧ q 10 = r 10 ∧ q 11 = r 11 ∧ q 12 = r 12 ∧ q 13 = r 13 ∧ q 14 = r 14 ∧
    q 15 = r 15 ∧ Keeps [3, 4] q r) ?_ ?_
  · refine ⟨?_, ?_, (?_ : _ + _ = _), ?_, ?_, ?_, ?_, ?_, ?_, by rv_keeps⟩
    case refine_3 => exact guard_place _
    all_goals rv_fact
  rintro q ⟨q2, q8, q9, q10, q11, q12, q13, q14, q15, kept⟩
  rv_run code'
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 3120#64, 3120)] m mid ∧
    ConnectEntry p lib cell r mid ∧ readLE mid (r 2 - 3008#64) 8 = r 2 - 2104#64)
    ⟨by region, ?_, by rv_fact⟩ ?_
  · constructor
    case host => exact host
    case code => exact code
    case coins => exact coins
    case headerCode => exact headerCode
    case links => exact links
    case grows => exact grows
    all_goals rv_fact
  rintro mid ⟨stores, saved, place⟩
  have now := EarlyState.start site stores saved
  have ready : BlockReady p H pow b (r 11) (r 12) c mid := site.ready_early stores now
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 140#64 := by subst regs'; rfl
  have w10 : w 10 = r 2 - 2104#64 := by subst regs'; rv_fact
  have w11 : w 11 = r 11 := by subst regs'; rv_fact
  have w18 : w 18 = r 2 - 2104#64 := by subst regs'; rv_fact
  have regs : EarlyRegs r w := by
    subst regs'
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear regs'
  have below : w 2 - 4272#64 = r 2 - 7392#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_blockHash (r := w) (x := b.header) saved.host saved.headers tools.check.hasher
    saved.headerCode.hasher (by rw [w1]; decide) (by rw [below]; region)
    (w11 ▸ site.ready.header.frozen now.over.same) (by rw [w10]; region)
    (by rw [below, w10]; region)
  refine leads_after call saved.host.keep ?_
  rw [w1, w10, below]
  intro q out top kept stores ⟨q10, hash⟩ still
  have q18 : q 18 = r 2 - 2104#64 := (kept 18 (by decide)).trans w18
  replace regs := regs.after (w := q) (by rv_keeps)
  replace place : readLE out (r 2 - 3008#64) 8 = r 2 - 2104#64 := by rv_fact
  replace ⟨now, ready⟩ := site.stores now ready stores still (by
    rv_each ⟨early_locals (by region), early_calls (by region)⟩)
  clear call w1 w10 w11 w18 below kept top stores still q10
  obtain ⟨h, pointer, text⟩ := (site.branch.1.frozen now.over.same).hash
  obtain ⟨-, -, -, u26, -⟩ := id regs
  obtain ⟨links, -⟩ := site.branch.1.links
  rw [← site.tip] at links pointer
  have code' := connectOpens_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 158#64 := by subst regs'; rfl
  have w10 : w 10 = h := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 2104#64 := by subst regs'; rv_fact
  have w12 : w 12 = BitVec.ofNat 64 32 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u26 q18
    rv_keeps)
  clear regs'
  have size : b.header.hash.bytes.length = 32 := b.header.hash.length_val
  have same : e.2.hash.bytes = b.header.hash.bytes := by rw [site.header]
  rw [same] at text
  have away := now.over.away (r 2 - 1051696#64, 1051696) (.head _)
  have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  obtain ⟨⟨shown, fixed⟩, -⟩ := id text
  rw [size] at shown fixed
  have call := leads_order (r := w) (m := out) (n := 32) (al := 1) (be := 8) tools.moves
    (by rw [w1]; decide) (by rw [below]; region) w12 (by decide) (w10 ▸ shown) (by rw [w11]; region)
    (by rw [below, w10]; region) (by rw [below, w11]; region)
  refine leads_after call now.saved.host.keep ?_
  rw [w1, w10, w11, below]
  intro q fin top kept stores order still
  have q10 : q 10 = 0#64 := (order_zero order text.same hash size size).2 rfl
  replace regs := regs.after (w := q) (by rv_keeps)
  replace hash : Spells (r 2 - 2104#64) b.header.hash.bytes fin := hash.copied (by
    rw [size]
    exact changes_copy stores (by simpa using by region))
  replace place : readLE fin (r 2 - 3008#64) 8 = r 2 - 2104#64 := by rv_fact
  replace ⟨now, ready⟩ := site.stores now ready stores still (by
    simpa using early_calls (by region))
  clear call w1 w10 w11 w12 below kept top stores still order text away same shown fixed pointer
  have code' := connectOpens_loaded (now.saved.code .connectBlock)
  rv_run code'
  exact .done ⟨rfl, regs, ⟨⟨hash, place⟩, ready⟩, F, now⟩

end BtcLean.Impl.ISA.RV64.Chain
