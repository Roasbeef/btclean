import BtcLean.Impl.ISA.RV64.VerifyScriptMemory
import BtcLean.Impl.ISA.RV64.VerifyScriptArguments
import BtcLean.Impl.ISA.RV64.VerifyScriptPush

/-!
  # The helper up to its encoding checks, for any script code

  The helper copies the script code, builds the push of the signature,
  deletes that push and releases it again.

  Checked claims:
  * Every call with a nonempty signature reaches the first encoding check.
  * The object then holds the reference deletion of the original script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open Verify (child)
open ScriptDelete (Removed Cleared)
open BtcLean.Script (findAndDelete pushEncoding)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The helper stands before its first encoding check with the deletion done. -/
structure Prepared (script signature key : List UInt8) (ptr address array buffer : Word)
    (t v : State) (ctx : LoopFrame) : Prop where
  /-- The copy, the push, the deletion and the release follow each other. -/
  path : ∃ data b out z u, ScriptPush script signature key ptr address array data t b out ctx ∧
    AtDelete array out z ctx.flags ∧ Removed script script (pushEncoding signature) z u ∧
    Cleared array ctx.flags u v
  /-- The object holds the reference deletion and every input is intact. -/
  memory : ScriptMemory 0 script (findAndDelete script (pushEncoding signature)) signature key
    buffer ptr address array t.regs v.mem
  /-- Both fixed registers are intact. -/
  globals : GlobalRegs t.regs v.regs

/-- Every call of the helper with a nonempty signature is prepared. -/
theorem prepare {ctx : LoopFrame}
    (call : SigCall script signature key ptr address array ctx.flags t)
    (bound : signature.length ≤ 520) (space : BeforeBuffer ptr address array signature key)
    (clear : (ctx.flags >>> 16) &&& 1 = 0) :
    ∃ buffer v, Prepared script signature key ptr address array buffer t v ctx := by
  have size := call.size.2
  obtain ⟨data, b, out, push⟩ := call.push bound space
  obtain ⟨z, invoke⟩ := push.invoke size
  have pattern := push.pattern bound
  have inputs : ScriptDelete.Inputs script script (pushEncoding signature) data z.mem := by
    rw [invoke.mem]
    exact ⟨push.pushed.image, size, push.guard bound, push.pushed.code, pattern,
      push.pushed.bytes⟩
  obtain ⟨u, removed⟩ := ScriptDelete.remove invoke inputs
  obtain ⟨v, cleared⟩ := removed.cleanup invoke clear size (invoke.mem.symm ▸ pattern)
  obtain ⟨buffer, memory⟩ := ofDeletion push space bound size invoke removed cleared
  have built : GlobalRegs t.regs b.regs := push.built.globals
  exact ⟨buffer, v, ⟨data, b, out, z, u, push, invoke, removed, cleared⟩, memory,
    (((built.trans (.of_restored push.pushed.regs.1)).trans invoke.globals).trans
      (.of_restored removed.restored)).trans cleared.globals⟩

/-- The remaining arguments are in their registers. -/
theorem Prepared.args (h : Prepared script signature key ptr address array buffer t v ctx)
    (bits : ctx.flags = argument flags) : Args flags 0 array v.regs := by
  obtain ⟨_, _, _, _, _, _, _, _, cleared⟩ := h.path
  have live := cleared.live
  rw [bits] at live
  exact .ofLive live

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
