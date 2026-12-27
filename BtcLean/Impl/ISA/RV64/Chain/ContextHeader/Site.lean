import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # A call of `ContextualCheckBlockHeader` in Core on RV64

  Checked claims:
  * `Site.since`: the facts still hold after changes of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the caller provides. A0 is the header, A1 the state, A3 the manager with
the parameters `P` at `a`, and A4 the entry of the previous block. The branch
`rest` ends below this entry. -/
structure Site (p : Permissions) (H : Heap (Data p)) (P : HeaderChainParams) (a : Word)
    (x last : BlockHeader) (rest : Branch) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 17248#64, 17248)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 17248#64) 17248
  /-- The header. -/
  header : HeaderAt p (r 10) x m
  /-- The manager. -/
  manager : ManagerAt p (r 13) a P m
  /-- The branch. -/
  branch : BranchAt p ((r 14, last) :: rest) m
  /-- The height of the header fits a signed number of 32 bits. -/
  small : rest.length + 1 < 2 ^ 31
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 17248#64, 17248) (r 11, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreRV64HeaderContextTextsBase coreRV64HeaderContextTexts m

variable {p : Permissions} {H : Heap (Data p)} {P : HeaderChainParams} {a : Word}
  {x last : BlockHeader} {rest : Branch} {r : Nat → Word} {m heap : Memory}

/-- The facts still hold after changes of the stack. -/
theorem Site.since (site : Site p H P a x last rest r m)
    (step : Since H [] [(r 2 - 17248#64, 17248)] 0 m heap) (keep : Frozen p m heap) :
    Site p H P a x last rest r heap :=
  { site with
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen keep
    manager := site.manager.frozen keep
    branch := site.branch.frozen keep
    state := site.state.since step (by simpa using site.stateGap)
    texts := site.texts.frozen keep }

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
