import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Regs
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.SizeWords
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Frame

/-!
# The end test of the walk in Core's count for a redeem script on x86-64

Checked claims:

* `redeemTest`: the loop ends when no byte is left.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ScriptPlaced TokenWalk walk_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {g : Flags} {lock sig rest : List UInt8} {m heap : Memory}

/-- The function is in the loop with the bytes `rest` in front of it. -/
structure RedeemWalk (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (sig : List UInt8) (m : Memory) (s : Word) (rest : List UInt8) (u : Nat → Word)
    (heap : Memory) : Prop extends RedeemRegs r u where
  /-- The frame. -/
  frame : ItemFrame p fs r m heap
  /-- The rest of the script and the data of the latest push. -/
  walk : ∃ data ptr b c, TokenWalk (user p) H (r 4 - 4328#64, 4328) (r 4 - 112#64)
    (r 4 - 104#64) (s + BitVec.ofNat 64 sig.length) sig m rest data ptr b c heap

set_option maxRecDepth 65536 in
/-- The test of the loop. -/
theorem redeemTest (host : Host p lib fs) (site : RedeemSite p H r lock sig m)
    (place : ScriptPlaced (r 6) s sig.length m) (now : RedeemWalk p H fs r sig m s rest u heap)
    (u0 : u 0 = readLE heap (r 4 - 112#64) 8) (u6 : u 6 = readLE m (r 6 + 28#64) 4)
    {post : State → Prop}
    (empty : rest = [] → ∀ q g, RedeemWalk p H fs r sig m s [] q heap →
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 171#64, q, g, heap, fs⟩ post)
    (more : rest ≠ [] → ∀ q g, RedeemWalk p H fs r sig m s rest q heap →
      q 6 = s + BitVec.ofNat 64 sig.length →
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 104#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 152#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨u4, u3, u5, df, kept⟩, frame, data, ptr, b, c, walk⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have small := site.sigAt.small
  obtain ⟨shown, fixed⟩ := site.sigAt.object.user
  have load := site.sigAt.object.first walk.held.same 8 (by decide)
  rw [walk.cursor] at u0
  have stop := walk.stop
  have none := walk_empty walk.text.room
  have code' := frame.code .redeemSigOpCount
  have state (q : Nat → Word) (q4 : q 4 = u 4) (q3 : q 3 = u 3) (q5 : q 5 = u 5) (df : Forward q)
      (rest' : Keeps [13, 14, 15] q r) : RedeemWalk p H fs r sig m s rest q heap :=
    ⟨⟨q4.trans u4, q3.trans u3, q5.trans u5, df, rest'⟩, frame, _, _, _, _, walk⟩
  rcases place with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · rw [size] at u6
    x_run code' 104 171
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    x_run code' 104 171
    rw [stop]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · obtain rfl := none.mp yes
      exact empty rfl _ _ (state _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps))
    · exact more (fun eq => no (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_keeps)) stop.symm
  · rw [size] at u6
    rw [start] at load
    x_run code' 104 171
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 104 171
    rw [block_size small, BitVec.add_comm _ s, stop]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact more (fun eq => Nat.not_le.mpr yes (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_keeps)) stop.symm
    · obtain rfl := none.mp (Nat.not_lt.mp no)
      exact empty rfl _ _ (state _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps))

end BtcLean.Impl.ISA.X86.Chain
