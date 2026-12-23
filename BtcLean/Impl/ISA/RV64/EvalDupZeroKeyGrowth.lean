import BtcLean.Impl.ISA.RV64.EvalDupGrowth
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyCall
import BtcLean.Impl.ISA.RV64.EvalBothZeroGrowth

/-!
  # OP_DUP growth resources for a null top vector

  Checked claims:
  * The helper can relocate every occupied slot and add a null header.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {sp slot buf ptr : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {response : State → Option State} {bias fn : Word} {t : State}
  {bytes : List UInt8}
open Payload.Sequence (Context retain)
variable {data stop guard canary : Word}
open Payload.Sequence (retainedSpan)
variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- The actual growth entry has the linked helper's caller frame,
stack bounds, constants, guard and a readable temporary source. -/
theorem EmptyVectorCall.growth
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : EmptyVectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot
      r m t items next) :
    StackCopy.GrowthInputs p (StackItems.withItems live items) t.mem t.regs
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112) guard canary slot items.length := by
  rw [← Payload.Initial.retainNull]
  have slots := h.inherited.contents.2.2
  obtain ⟨_, exit⟩ := h.exit
  have link : t.regs 1 &&& ~~~1 = t.regs 1 := by
    rw [h.link]
    exact Guard.aligned_add ctx.prog.ready.exec.1 (by decide)
  refine ctx.growthAt (items := items) h.prior h.images exit.check h.regs.1 link
    h.stack h.endPtr ?_ h.inherited.header
    (by rw [Payload.Initial.retainNull]; exact slots)
    h.inherited.pos h.limit
  rw [h.source]
  refine ⟨ctx.env.caller.field 648 24 (by decide), ctx.prog.access.field 648 24 (by decide),
    ?_, (belowReader sp).field 648 24 (by decide),
    ctx.copy.reserved.away.field 648 24 (by decide)⟩
  have := ctx.prog.aligned
  rw [BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

end BtcLean.Impl.ISA.RV64.Eval.Dup
