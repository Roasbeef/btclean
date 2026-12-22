import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterPattern

/-!
  # Retaining both RV64 input vectors after signature deletion

  The scanner writes below its caller and inside one inline object.
  The original signature and key vectors, saved frame, flags and
  code therefore survive through pattern cleanup.

  Checked claims:
  * DeleteFrame.store preserves both live input vectors.
  * DeleteFrame.saved preserves the signature helper's complete save area.
  * Deleted.codeMemory establishes the exact inputs to both encoding calls.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The vectors, logical script, code and caller fields consumed
after signature cleanup. The checker data come from the linked image. -/
structure CodeMemory (hash signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The helper's saved registers and original guard are still present. -/
  saved : CheckSaved r m
  /-- The caller's canary is unchanged. -/
  guard : readLE m 0x6028 8 = 0xc0ffee
  /-- The signature version is base. -/
  version : readLE m (checkFrame + 20) 4 = 0
  /-- The locking object holds the length of the actual script code. -/
  length : readLE m (checkFrame + 84) 4 = word (Spend.keyHashCode hash signature).length
  /-- The locking object contains exactly the script code used for hashing. -/
  code : Core.ScriptRange m (lockAt 0) (lockAt (Spend.keyHashCode hash signature).length)
    (Spend.keyHashCode hash signature)
  /-- The original arguments remain intact and owned by the caller. -/
  store : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
    (reader 20) 20
  /-- The fixed program, vtable and checker pointer have not changed. -/
  image : ImageAt hash m

omit supplied in
/-- Neither script deletion nor a nested call changes either stack
vector, its storage or the header linking to the original array. -/
theorem DeleteFrame.store (h : DeleteFrame m heap)
    (old : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) :
    Store permissions live heap (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20 := by
  have low : DisjointRead deleteScratch 336 (sp + 56) 24 := away (by decide)
  have high : DisjointRead (lockAt 0) 32 (sp + 56) 24 := away (by decide)
  exact ⟨old.pos, old.fits, old.header.after fun i hi => h _ _
    (low.field i 8 hi) (high.field i 8 hi), old.afterReads fun _ _ _ sep =>
    h _ _ (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide))), old.reader⟩

omit supplied in
/-- The saved caller state lies above the output object. -/
theorem DeleteFrame.saved (h : DeleteFrame m heap) (old : CheckSaved r m) :
    CheckSaved r heap := by
  unfold DeleteFrame at h
  simpa (disch := exact away (by decide)) only [CheckSaved, h] using old

/-- The original builder, deletion and cleanup give the actual
verification inputs with the independent script code in memory. -/
theorem Deleted.codeMemory {ctx : LoopFrame} (h : Deleted hash signature x y)
    (built : BuiltPush hash signature key ptr address array data s t b out ctx)
    (call : AtDelete array out x ctx.flags)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CodeMemory hash signature key ptr address array t.regs y.mem := by
  have output := h.output
  rw [Spend.findAndDelete_keyHashCode size] at output
  have frame := output.frame
  rw [call.mem] at frame
  exact ⟨frame.saved built.pushed.saved, output.guard (built.inputs call bound).guard,
    (frame _ _ (away (by decide)) (away (by decide))).trans built.pushed.lengths.1,
    output.length, output.script, frame.store built.pushed.store, h.image⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
