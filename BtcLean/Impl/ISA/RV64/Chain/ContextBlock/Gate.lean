import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame

/-!
  # The activation of BIP 34 in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `gate`: the function checks the height in the first script from the activation height on.
  * `heights`: afterwards it loads the parameters and the height again.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a n : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {c : Nat} {post : State → Prop}

set_option hygiene false in
/-- The registers of the witness check. The argument is the continuation. -/
local macro "to_witness " next:term:max : tactic => `(tactic|
  (refine $next _ { stage with
      regs := stage.regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) } ?_ ?_
   · rv_keeps
   · rv_fact
     rfl
   · rv_fact))

set_option maxRecDepth 65536 in
/-- The function loads the parameters and the height. -/
theorem heights (site : Site p H P a rest b r m)
    (stage : Stage p lib H cell n c r m u heap)
    (next : ∀ u, Stage p lib H cell n c r m u heap →
      u 14 = BitVec.ofNat 64 rest.length → u 15 = a →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 714#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1224#64, u, heap⟩ post := by
  have low := site.low
  have ⟨⟨shown1, fixed1⟩, chain, params⟩ := site.manager.frozen stage.later
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
  have code' := stage.saved.code .contextualCheckBlock
  rcases rest with _ | ⟨e, rest⟩
  · have tip : r 13 = 0#64 := site.tip
    rv_run code' 714
    to_witness next
  · have entry := (site.branch.frozen stage.later).1
    have ⟨shown4, fixed4⟩ := entry.links
    have height := entry.height
    have live := stage.saved.host.live (a := e.1) (by region)
    have tip : r 13 = e.1 := site.tip
    rv_run code' 714
    refine leads_branch (fun yes => absurd yes live) fun _ => ?_
    rv_run code' 714
    change rest.length + 1 < 2 ^ 31 at low
    rw [narrow_ofNat, signed_small (by omega), count_up low]
    to_witness next

set_option hygiene false in
/-- The registers of the check of the height. -/
local macro "to_height" : tactic => `(tactic|
  (refine due (by simp only [List.length_nil, List.length_cons]; omega) _ { stage with
      regs := stage.regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) }
   rv_keeps))

set_option maxRecDepth 65536 in
/-- The function compares the height with the activation height. -/
theorem gate (site : Site p H P a rest b r m)
    (stage : Stage p lib H cell (.ofNat 64 rest.length) c r m u heap)
    (due : P.bip34Height ≤ rest.length → ∀ u,
      Stage p lib H cell (.ofNat 64 rest.length) c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 428#64, u, heap⟩ post)
    (soon : ¬P.bip34Height ≤ rest.length → ∀ u,
      Stage p lib H cell (.ofNat 64 rest.length) c r m u heap →
      u 14 = BitVec.ofNat 64 rest.length → u 15 = a →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 714#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 406#64, u, heap⟩ post := by
  have low := site.low
  have ⟨⟨shown1, fixed1⟩, chain, params⟩ := site.manager.frozen stage.later
  have ⟨⟨shown2, fixed2⟩, bip34, csv, segwit, small⟩ := params
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
  have code' := stage.saved.code .contextualCheckBlock
  have sign : (BitVec.ofNat 64 P.bip34Height).toInt = P.bip34Height := toInt_small (by omega)
  rcases rest with _ | ⟨e, rest⟩
  · have tip : r 13 = 0#64 := site.tip
    rv_run code' 428 714 708
    rv_run code' 428 714
    rw [narrow_ofNat, signed_small small.1, sign]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · to_height
    · rv_run code' 714
      to_witness (soon (by simp only [List.length_nil]; omega))
  · have entry := (site.branch.frozen stage.later).1
    have ⟨shown4, fixed4⟩ := entry.links
    have height := entry.height
    have live := stage.saved.host.live (a := e.1) (by region)
    have tip : r 13 = e.1 := site.tip
    change rest.length + 1 < 2 ^ 31 at low
    have next : (BitVec.ofNat 64 (rest.length + 1)).toInt = rest.length + 1 :=
      toInt_small (by omega)
    rv_run code' 428 714 708
    refine leads_branch (fun yes => absurd yes live) fun _ => ?_
    rv_run code' 428 714
    rw [narrow_ofNat, signed_small (by omega), count_up low, narrow_ofNat, signed_small small.1,
      sign, next]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · to_witness (soon (by simp only [List.length_cons]; omega))
    · to_height

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
