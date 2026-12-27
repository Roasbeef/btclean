import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call of `ContextualCheckBlockHeader` in Core on x86-64

  Checked claims:
  * `Site.since`: the facts still hold after changes of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt HeaderAt FreshState Since)
open BtcLean.Impl.ISA.RV64.Chain.ContextHeader (ManagerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller provides. RDI is the header, RSI the state, RCX the manager
with the parameters `P` at `a`, and R8 the entry of the previous block. The branch
`rest` ends below this entry. -/
structure Site (p : Permissions) (H : Heap (UserData p)) (P : HeaderChainParams) (a : Word)
    (x last : BlockHeader) (rest : Branch) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 17208#64, 17208)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 17208#64) 17216
  /-- The header. -/
  header : HeaderAt (user p) (r 7) x m
  /-- The manager. -/
  manager : ManagerAt (user p) (r 1) a P m
  /-- The branch. -/
  branch : BranchAt (user p) ((r 8, last) :: rest) m
  /-- The height of the header fits a signed number of 32 bits. -/
  small : rest.length + 1 < 2 ^ 31
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 17208#64, 17216) (r 6, 72)
  /-- The constant for the shift of a target. -/
  ones : Constant p coreAMD64OnesBase coreAMD64Ones m
  /-- The long texts of the rejections. -/
  texts : Literals p coreAMD64ContextTextsBase coreAMD64ContextTexts m
  /-- The short texts of the rejections. -/
  reasons : Literals p coreAMD64ContextReasonsBase coreAMD64ContextReasons m

variable {p : Permissions} {H : Heap (UserData p)} {P : HeaderChainParams} {a : Word}
  {x last : BlockHeader} {rest : Branch} {r : Nat → Word} {m heap : Memory}

/-- The facts still hold after changes of the stack. -/
theorem Site.since (site : Site p H P a x last rest r m)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (keep : Frozen (user p) m heap) :
    Site p H P a x last rest r heap := by
  have step : Since H [] [(r 4 - 17208#64, 17208)] 0 m heap :=
    .changes changed (by simpa using site.stackTaken.head 17208 (by decide))
  have link := site.link
  exact { site with
    link := by
      have : readLE heap (r 4) 8 = readLE m (r 4) 8 := by x_fact
      rwa [this]
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen keep
    manager := site.manager.frozen keep
    branch := site.branch.frozen keep
    state := site.state.since step (by
      simpa using site.stateGap.mono (.head (by decide)))
    ones := site.ones.frozen keep
    texts := site.texts.frozen keep
    reasons := site.reasons.frozen keep }

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
