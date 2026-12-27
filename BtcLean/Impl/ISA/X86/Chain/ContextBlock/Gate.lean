import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The activation of BIP 34 in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `gate`: the function checks the height in the first script from the activation height on.
  * `heights`: afterwards it loads the parameters and the height again.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a n : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c : Nat} {post : State → Prop}

set_option hygiene false in
/-- The registers of the witness check. The argument is the continuation. -/
local macro "to_witness " next:term:max : tactic => `(tactic|
  (refine $next _ _ { stage with
      regs := stage.regs.keep (l := [3, 4, 5, 12, 48]) ?_ (by decide) } ?_ ?_
   · x_keeps
   · x_fact
     try rfl
   · x_fact))

/-- The next height. -/
private theorem next_height {n : Nat} :
    (BitVec.ofNat 64 n).setWidth 32 + 1#32 = BitVec.ofNat 32 (n + 1) := by
  rw [narrow_ofNat]
  exact (BitVec.ofNat_add ..).symm

set_option hygiene false in
/-- The registers of the check of the height. -/
local macro "to_height" : tactic => `(tactic|
  (refine due (by simp only [List.length_nil, List.length_cons]; omega) _ _ { stage with
      regs := stage.regs.keep (l := [3, 4, 5, 12, 48]) ?_ (by decide) }
   x_keeps))

set_option maxRecDepth 65536 in
/-- The function loads the parameters and the height. -/
theorem heights (site : Site p H P a rest b r m) (host : Host p lib fs)
    (stage : Stage p H fs n c r m u heap)
    (next : ∀ u g, Stage p H fs n c r m u heap → u 2 = BitVec.ofNat 64 rest.length → u 0 = a →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 634#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1669#64, u, g, heap, fs⟩ post := by
  have low := site.low
  have stack := site.stack
  have ⟨link1, chain, params⟩ := site.manager.frozen stage.later
  have ⟨shown1, fixed1⟩ := link1.user
  have ⟨u3, u4, u5, u12, df⟩ := stage.regs
  have index := stage.index
  have manager := stage.manager
  have code' := stage.saved.code .contextualCheckBlock
  rcases rest with _ | ⟨e, rest⟩
  · have tip : r 1 = 0#64 := site.tip
    x_run code' 634
    to_witness next
  · have entry := (site.branch.frozen stage.later).1
    have ⟨shown4, fixed4⟩ := entry.links.user
    have height := entry.height
    have live := host.live (a := e.1) (by region)
    have tip : r 1 = e.1 := site.tip
    x_run code' 634
    refine leads_branch (fun yes => absurd yes live) fun _ => ?_
    x_run code' 634
    change rest.length + 1 < 2 ^ 31 at low
    rw [next_height, wide_small (by omega)]
    to_witness next

set_option maxRecDepth 65536 in
/-- The function compares the height with the activation height. -/
theorem gate (site : Site p H P a rest b r m) (host : Host p lib fs)
    (stage : Stage p H fs (.ofNat 64 rest.length) c r m u heap)
    (due : P.bip34Height ≤ rest.length → ∀ u g,
      Stage p H fs (.ofNat 64 rest.length) c r m u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 484#64, u, g, heap, fs⟩ post)
    (soon : ¬P.bip34Height ≤ rest.length → ∀ u g,
      Stage p H fs (.ofNat 64 rest.length) c r m u heap →
      u 2 = BitVec.ofNat 64 rest.length → u 0 = a →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 634#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 440#64, u, g, heap, fs⟩ post := by
  have low := site.low
  have stack := site.stack
  have ⟨link1, chain, params⟩ := site.manager.frozen stage.later
  have ⟨shown1, fixed1⟩ := link1.user
  have ⟨heights, bip34, csv, segwit, small⟩ := params
  have ⟨shown2, fixed2⟩ := heights.user
  have ⟨u3, u4, u5, u12, df⟩ := stage.regs
  have index := stage.index
  have manager := stage.manager
  have code' := stage.saved.code .contextualCheckBlock
  rcases rest with _ | ⟨e, rest⟩
  · have tip : r 1 = 0#64 := site.tip
    x_run code' 484 634
    x_run code' 484 634
    rw [narrow_ofNat, toInt_small32 small.1]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · to_height
    · x_run code' 634
      to_witness (soon (by simp only [List.length_nil]; omega))
  · have entry := (site.branch.frozen stage.later).1
    have ⟨shown4, fixed4⟩ := entry.links.user
    have height := entry.height
    have live := host.live (a := e.1) (by region)
    have tip : r 1 = e.1 := site.tip
    change rest.length + 1 < 2 ^ 31 at low
    x_run code' 484 634
    refine leads_branch (fun yes => absurd yes live) fun _ => ?_
    x_run code' 484 634
    rw [next_height, narrow_ofNat, toInt_small32 low, toInt_small32 small.1, wide_small (by omega)]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · to_witness (soon (by simp only [List.length_cons]; omega))
    · to_height

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
