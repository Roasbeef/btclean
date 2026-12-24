import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperJump
import BtcLean.Impl.ISA.RV64.VerifyVectorSignature

/-!
  # Separating both CScript objects from the RV64 caller

  The copy fits in the lower half of the helper frame. The original
  script and verifier stack remain available at the nested call.

  Checked claims:
  * The inline script retains the complete twenty-byte commitment and suffix.
  * The copy and the new push object preserve the version, guard and saved registers.
  * The original vectors remain in separate allocations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {heap copied built : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The complete script range at the original address contains the
P2PKH template with the selected twenty-byte commitment. -/
theorem ImageAt.lockingProgram (h : ImageAt hash m) (size : hash.length = 20) :
    Core.ScriptRange m 0x10000 (0x10000 + 25) (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have length : pk.length = 25 := by simp [pk, size]
  have small : pk.length ≤ 10000 := by omega
  have view := Core.SequenceScript.scriptWith (fallback := supplied.bytes) (base := 0x10000)
    (i := imageIndex 0x10000) (ordered small) rfl small (by decide)
  rw [length] at view
  have span : Span staticByte 0x10000 25 := staticSpan (by decide)
  exact view.after fun i hi => h _ (span.2 i (by omega))

omit supplied in
/-- The copy and the second CScript occupy only the lower half of the
helper frame. The other half contains all the saved registers. -/
theorem checkLower (init : Framed m heap checkFrame 120)
    (first : Framed heap copied (checkFrame + 56) 25)
    (second : Framed copied built (checkFrame + 88) 32) :
    Framed m built checkFrame 120 := by
  intro a n gap
  exact (second _ _ (gap.storeField 88 32 (by decide))).trans
    ((first _ _ (gap.storeField 56 25 (by decide))).trans (init a n gap))

omit supplied in
/-- The two local CScript objects leave the saved registers and guard intact. -/
theorem CheckSaved.after (h : CheckSaved r m) (frame : Framed m heap checkFrame 120) :
    CheckSaved r heap := by
  simpa (disch := decide) only [CheckSaved, Eval.abovePrefix frame] using h

omit supplied in
/-- Both script writes preserve the signature version and the script length. -/
theorem CheckLengths.after (h : CheckLengths heap)
    (first : Framed heap copied (checkFrame + 56) 25)
    (second : Framed copied built (checkFrame + 88) 32) : CheckLengths built := by
  exact ⟨(second _ _ (away (by decide))).trans ((first _ _ (away (by decide))).trans h.1),
    (second _ _ (away (by decide))).trans ((first _ _ (away (by decide))).trans h.2)⟩

/-- The inline range contains the entire original locking program after
the helper initializes the signature push object directly above it. -/
theorem inlineLock (image : ImageAt hash heap) (size : hash.length = 20)
    (copy : Core.Copy.Prefix heap copied 0x10000 (checkFrame + 56) 25 25)
    (frame : Framed copied built (checkFrame + 88) 32) :
    Core.ScriptRange built (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
  have view := image.lockingProgram size
  have gap : DisjointRead (checkFrame + 88) 32 (checkFrame + 56) 25 := away (by decide)
  refine ⟨?_, view.bound, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil, size]
    decide
  intro i hi
  have small : i < 25 := by simpa [size, Nat.add_assoc] using hi
  exact (frame.byte gap small).trans ((copy.2 i small).trans (view.contents i hi))

/-- Writes confined to the helper frame preserve the caller's stack,
both original vector payloads and the reader allocation. -/
theorem VectorAtSigCall.afterFrame {ctx : LoopFrame}
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) (frame : Framed t.mem heap checkFrame 240) :
    SignatureStore heap signature key ptr address array := by
  have h := call.active.store
  have sub := ctx.sub
  have gap : DisjointRead checkFrame 240 (sp + 56) 24 := away (by decide)
  refine ⟨⟨h.pos, h.fits, h.header.after fun i hi => frame _ _ (gap.field i 8 hi),
    ?_, Core.StackItems.restrictFresh h.reader (fun _ gap =>
      gap.imp_left (Core.StackItems.mono sub))⟩, signed⟩
  obtain ⟨bytes, owned, slots⟩ :=
    h.afterReads (out := heap) (fun _ _ _ sep => frame _ _ (sep _ _ (ctx.span (by decide))))
  exact ⟨bytes, owned.restrict sub,
    Core.StackItems.restrictFresh slots (fun _ => Core.StackItems.mono sub)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
