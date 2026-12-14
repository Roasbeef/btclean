import BtcLean.Impl.ISA.RV64.EvalDupInvoke
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceLayout

/-!
  # RV64 stack growth inputs for the OP_DUP temporary

  The caller retains the temporary and the original payload during
  relocation. The old header array is released after the move.

  Checked claims:
  * The linked growth call meets the same ABI and access conditions
    as a data push, with the temporary as its source.
  * The resolved memmove stub and jump slot survive both the
    temporary copy and the helper's spills.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- The actual growth entry has the linked helper's caller frame,
stack bounds, constants, guard and a readable temporary source. -/
theorem Call.growth
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next) :
    StackCopy.GrowthInputs p (retain live items ptr bytes.length) t.mem t.regs
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112) guard canary slot items.length := by
  have stack := h.inherited.contents
  have slots := stack.2.1.withReader stack.2.2 h.fresh
  obtain ⟨_, exit⟩ := h.exit
  have link : t.regs 1 &&& ~~~1 = t.regs 1 := by
    rw [h.link]
    exact Guard.aligned_add ctx.prog.ready.exec.1 (by decide)
  refine ctx.growthAt (items := items) h.prior h.images exit.check h.regs.1 link
    h.stack h.endPtr ?_ h.inherited.header slots.2.1
    h.inherited.pos h.limit
  rw [h.source]
  refine ⟨ctx.env.caller.field 648 24 (by decide), ctx.prog.access.field 648 24 (by decide),
    ?_, (belowReader sp).field 648 24 (by decide),
    ctx.copy.reserved.away.field 648 24 (by decide)⟩
  have := ctx.prog.aligned
  rw [BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

/-- The original library slot still names the same function at
the second copy. The library must retain both arrays. -/
theorem Call.bulk
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Payload.AppendCopy p (retain live items ptr bytes.length)
      response fn slot bytes.length items.length) :
    StackCopy.GrowthBulk p (retain live items ptr bytes.length) response
      bias fn (sp + -112) slot items.length bytes.length t.mem := by
  intro many
  obtain ⟨⟨image, exec, access, value, aligned⟩, code, cell, low, safe, away⟩ := lib many
  have same := (h.prior _ _ cell low safe.1 away).trans (pending_read _ safe.2)
  exact ⟨⟨h.images image exec code, exec, access, same.trans value, aligned⟩,
    retainedSpan code, writableApart ctx.copy.copy.write exec.2,
    retainedSpan cell, low, runtime many⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
