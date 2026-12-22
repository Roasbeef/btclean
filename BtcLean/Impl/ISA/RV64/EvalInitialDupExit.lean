import BtcLean.Impl.ISA.RV64.EvalDupExit
import BtcLean.Impl.ISA.RV64.EvalInitialDupDelete

/-!
  # Restoring the interpreter after the mixed OP_DUP copy

  Checked claims:
  * The guard, saved registers and original program survive the call.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {base sp slot buf ptr : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {bias fn : Word} {t : State} {bytes : List UInt8}
open Payload.Sequence (Context)
variable {data stop guard canary : Word}
variable {v : State}
variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- Restoring the caller frame and the division constant requires
only the live reads outside the helper frame and stack object. -/
theorem VectorCall.exitReady
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : VectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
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
