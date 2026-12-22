import BtcLean.Impl.ISA.X86.VerifyNullCopyFrame
import BtcLean.Impl.ISA.X86.VerifySavedPairBuildInput

/-!
  # An OP_0 caller at the signature-script builder

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The null signature vector is the original first operand.
  * The builder can read its vector header without reading a signature payload.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual builder entry during base CHECKSIG. The scriptCode
copy and the blank signature script occupy adjacent 32-byte objects. -/
structure VectorBuildInput (hash signature key : List UInt8) (array ptr address : Word)
    (s t : State) : Prop where
  /-- Both handler arguments name consecutive slots in this same array. -/
  vectors : s.regs 7 = array ∧ s.regs 6 = array + 24
  /-- The method executed the legacy branch and actual copy loop. -/
  path : CopyPath s t
  /-- The linked target is the CScript signature builder. -/
  pc : t.pc = coreAMD64BuildSignatureScriptBase
  /-- The complete builder is still mapped. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript t.mem
  /-- The loader grants execute access to the method. -/
  exec : UserSpan permissions.executable coreAMD64BuildSignatureScriptBase
    coreAMD64BuildSignatureScript.size
  /-- The nested return link is immediately below the helper frame. -/
  top : t.regs 4 = helperSP - 8
  /-- The first argument addresses an empty CScript. -/
  blank : Core.Storage t.mem (t.regs 7) (t.regs 7) 0
  /-- The second argument is the original signature vector. -/
  arg : t.regs 6 = array
  /-- The scriptCode object stores the 25-byte locking script inline. -/
  code : Core.Storage t.mem (helperSP + 48) (helperSP + 48) 25
  /-- Every copied byte agrees with the locking script. -/
  view : Core.ScriptRange t.mem (helperSP + 48) (helperSP + 73)
    (Script.payToPubKeyHashScript hash)
  /-- The interpreter's own main stack still contains both original slots. -/
  stack : ItemStack permissions live t.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The external program, mappings and original callers survive. -/
  source : NullSource hash t.mem
  /-- The current helper's saved registers are also intact. -/
  saved : HelperSaved t.mem s.regs
  /-- The helper guard matches the TLS slot. -/
  canary : readLE t.mem (helperSP + 120) 8 = readLE t.mem (0x6000 + 40) 8
  /-- Both nested links identify the next instruction in their caller. -/
  links : readLE t.mem (t.regs 4) 8 = coreAMD64EvalCheckSigBase + 539 ∧
    readLE t.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704
  /-- The checker pointer and zero version are still saved. -/
  mode : readLE t.mem helperSP 8 = 0x4800 ∧ readLE t.mem (helperSP + 44) 4 = 0
  /-- The Boolean result byte has not been changed. -/
  initial : readLE t.mem (sp + 178) 1 = 1
  /-- No checked instruction has set DF. -/
  direction : t.directionFlag = false

/-- The same call reaches the mapped builder with the whole script
copy and both original payload allocations. -/
theorem NullSigInvocation.builder {flags : Script.Flags}
    (h : NullSigInvocation flags hash key v u entry s)
    (size : hash.length = 20) :
    ∃ t, VectorBuildInput hash [] key (Core.SequencePool.headers 4) 0 keySlot s t := by
  obtain ⟨t, path⟩ := h.copy
  obtain ⟨_, before, _, after, entered⟩ := path.via
  have src := path.nullSource h.source
  have view := h.source.program size
  have link := h.link
  rw [h.top] at link
  exact ⟨t, h.vectors, path, entered.pc, src.builderCode size,
    executable (by decide) (by decide +kernel),
    entered.top, path.blank, path.args.2.trans h.vectors.1, path.inlineSize,
    path.inlineView view size, path.withNull h.stack, src, path.saved.1,
    path.saved.2, path.links link,
    path.mode, (path.frame _ _ (separate (by decide) (by decide) (by decide))).trans h.result.2,
    after.direction.trans (before.direction.trans h.direction)⟩

/-- The builder reads the first header and its end pointer. This does
not require an allocated payload for the empty signature. -/
theorem VectorBuildInput.operand
    (h : VectorBuildInput hash signature key array ptr address s t) :
    UserSpan permissions.readable (t.regs 6) 24 ∧
      Core.Output.Holds t.mem (t.regs 6) ptr (ptr + word signature.length) signature := by
  obtain ⟨contents, _, slots⟩ := h.stack.storage
  rw [h.arg]
  exact ⟨by simpa [UserSpan] using slots.1.2.1.field 0 24 (by decide),
    by simpa [word] using contents 0 (by simp)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
