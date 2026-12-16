import BtcLean.Impl.ISA.X86.VerifyUnlockSigSaved

/-!
  # The loaded x86-64 signature-builder entry

  The nested call must enter the pinned CScript method with the
  actual unlocking signature as its argument. The checker is still
  represented only by the pointer carried from the verifier.

  Checked claims:
  * The original loader provides the linked body at the reached PC.
  * Both scripts, the original payloads and both caller frames survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable {s : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same source of the script and interpreter images supplies
the pinned CScript signature builder. -/
theorem Source.builderCode (start : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact start.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64BuildSignatureScriptBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

/-- The actual builder entry during base CHECKSIG. The scriptCode
copy and the blank signature script occupy adjacent 32-byte objects. -/
structure AtSignatureBuilder (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry s t : State) : Prop where
  /-- The handler supplied the bound signature-helper arguments. -/
  start : BoundSigCall hash signature key array ptr address v u entry s
  /-- The method executed the legacy branch and actual copy loop. -/
  path : BuilderPath s t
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
  /-- The interpreter's own main stack still contains both live vectors. -/
  stack : MainStack permissions live t.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The external program, mappings and original callers survive. -/
  source : Source hash t.mem
  /-- The two outer return frames are intact. -/
  caller : Caller t.mem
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
theorem BoundSigCall.builder (h : BoundSigCall hash signature key array ptr address v u entry s)
    (size : hash.length = 20) :
    ∃ t, AtSignatureBuilder hash signature key array ptr address v u entry s t := by
  obtain ⟨t, path⟩ := h.build
  obtain ⟨_, before, _, after, entered⟩ := path.via
  have src := path.source h.source
  have view := h.view
  rw [h.first, h.script.2] at view
  have link := h.link
  rw [h.top] at link
  exact ⟨t, h, path, entered.pc, src.builderCode size, executable (by decide) (by decide +kernel),
    entered.top, path.blank, path.args.2.trans h.vectors.1, path.inlineSize,
    path.inlineView view size, path.stack h.stack, src, path.caller h.caller, path.saved.1,
    path.saved.2, path.links link,
    path.mode, (path.frame _ _ (separate (by decide) (by decide) (by decide))).trans h.result.2,
    after.direction.trans (before.direction.trans h.direction)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
