import BtcLean.Impl.ISA.RV64.EvalDupDelete
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceResult

/-!
  # RV64 exit resources after releasing the OP_DUP temporary

  Only the stack object and the child frame can change during
  the insertion and deletion. The next cursor and all the
  saved registers lie outside both.

  Checked claims:
  * The original saved frame, empty work vectors, guard and
    reciprocal survive until the common depth check.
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

open Payload.Sequence (Store installed retained retainedCaller)
variable {v : State}

variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- Restoring the caller frame and the division constant requires
only the live reads outside the helper frame and stack object. -/
theorem Call.exitReady
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript v.mem)
    (keep : Eval.Copy.Kept live sp (r 10) t.mem v.mem) :
    let base := bias + coreRV64EvalScriptBase
    (∃ saved, ExitFrame p saved v.mem base sp guard canary r) ∧
      Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree v.mem ∧
      DataAccess p.readable (base + 0x2ab478#64) 8 := by
  obtain ⟨saved, exit⟩ := h.exit
  have field := Eval.Copy.slot keep ctx.copy.reserved
  obtain ⟨mapped, read, safe⟩ := (h.growth ctx).inv
  rw [BitVec.add_assoc] at mapped read safe
  refine ⟨⟨saved, image, exit.exec, exit.access, exit.aligned, exit.stack, exit.link,
    Payload.canaryAt ctx.copy exit.check (fun _ _ _ => rfl) keep, exit.saved,
    fun off lo hi => (field off hi).trans (exit.kept off lo hi), exit.out,
    (field _ (by decide)).trans exit.alt, (field _ (by decide)).trans exit.last,
    (field _ (by decide)).trans exit.empty⟩, ?_, read⟩
  intro i hi
  have fits : i + 1 ≤ coreRV64InverseThree.size := hi
  have apart : DisjointRead (r 10) 24 (bias + coreRV64EvalScriptBase + 0x2ab478#64)
      coreRV64InverseThree.size := ctx.copy.reserved.factor
  have eq := keep _ _ (ctx.copy.factor.field i 1 fits) (safe.field i 1 fits)
    (apart.field i 1 fits)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Dup
