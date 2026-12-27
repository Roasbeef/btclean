import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckCover
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckRegs
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckSite
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootSaved

/-!
  # The frame of CheckMerkleRoot in Core on x86-64

  Checked claims:
  * `RootSaved.copied`: the frame survives a step that keeps its bytes.
  * `rootLeave`: the end of the function returns the value of R12.
  * `RootCheckSite.desk`: the places of the rejections.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Desk below fixed_copy taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {b : BtcLean.Block} {fs : Word}
  {r u : Nat → Word} {m mid heap : Memory} {g : Flags} {post : State → Prop}

/-- The frame survives a step that keeps its bytes. -/
theorem RootSaved.copied (h : RootSaved p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 48#64) (r 4 - 48#64) 56) :
    RootSaved p fs r m heap := by
  obtain ⟨code, link, s13, s12, s5, s3, sg⟩ := h
  have guard := fixed_copy (p := user p) same host.guardFixed
  have code := code.frozen same
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The function returns the value of R12. -/
theorem rootLeave (host : Host p lib fs) (site : RootCheckSite p H b r m)
    (saved : RootSaved p fs r m heap) (u4 : u 4 = r 4 - 168#64) (kept : Keeps [14, 15] u r)
    (df : Forward u)
    (next : ∀ q g, q 0 = ((u 12).setWidth 32).setWidth 64 → q 4 = r 4 + 8#64 →
      Keeps Wide.saved q r → Forward q → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 45#64, u, g, heap, fs⟩ post := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkMerkleRoot
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- The ranges of a rejection. The string that the function makes first is the message. -/
abbrev rootPlaces (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 72), (r 4 - 88#64, 32), (r 4 - 120#64, 32), below (r 4 - 168#64)]

/-- The places of the rejections. -/
theorem RootCheckSite.desk (site : RootCheckSite p H b r m) :
    Desk (user p) H (rootPlaces r) (r 4 - 168#64) (r 6) (r 4 - 88#64) (r 4 - 120#64) m := by
  obtain ⟨_, _, stack, _, stackTaken, _, _, _, _, ⟨state, stateTaken, _, _, _⟩, stateGap, _, _⟩ :=
    site
  have low : r 4 - 168#64 - 4272#64 = r 4 - 4440#64 := by
    rw [BitVec.sub_sub]
    rfl
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := state
  constructor
  case stackIn => exact ⟨_, by simp, .refl⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨(r 4 - 88#64, 32), by simp, .refl⟩
  case twoIn => exact ⟨(r 4 - 120#64, 32), by simp, .refl⟩
  all_goals
    try rw [low]
    first
      | exact stateTaken
      | exact taken_part stackTaken (by region)
      | (change Owned (reads p) (writes p) _ _; region)
      | region

end BtcLean.Impl.ISA.X86.Chain
