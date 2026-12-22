import BtcLean.Impl.ISA.X86.VerifyNullInlineReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairBuiltPush

/-!
  # The actual OP_0 push in the null-signature helper

  The measured vector bounds are equal. The checked branch skips the byte loop.

  Checked claims:
  * EvalChecksig receives the exact one-byte search script and original input vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature

variable {hash key : List UInt8} {array : Word} {flags : Script.Flags}
  {s t u v entry z out x y start done last origin target : State}
  {m : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper copies the script, inserts the marker and takes the empty
range branch before returning the one-byte push to the same caller. -/
structure NullBuiltPush (flags : Script.Flags) (hash key : List UInt8)
    (array : Word) (origin start t done last : State) : Prop where
  /-- The caller reaches the direct push through both linked shift calls. -/
  via : ∃ z out x stub back, VectorSignatureHeader hash [] key array 0 keySlot start t z out out ∧
    AtCapacity [] 0 out x ∧ NullCheckCaller flags key origin x.mem ∧
    PayloadCall [] 0 x stub ∧ DirectShift [] stub back ∧ AtPayloadEnd [] pushObject back done
  /-- Both script objects and the original vector headers are live at RET. -/
  pushed : AtVectorPush hash [] key 0 keySlot array pushObject start t done last
  /-- The original caller, empty reader and alternate stack remain live. -/
  caller : NullCheckCaller flags key origin last.mem

/-- The reached helper call builds the single byte OP_0. Its payload
range is empty, so the linked count test bypasses the byte loop. -/
theorem NullSigInvocation.build
    (h : NullSigInvocation flags hash key origin u entry start)
    (size : hash.length = 20) :
    ∃ t done last, NullBuiltPush flags hash key (Core.SequencePool.headers 4)
      origin start t done last := by
  obtain ⟨t, builder⟩ := h.builder size
  obtain ⟨z, first⟩ := builder.insert size (by decide)
  obtain ⟨out, marker⟩ := first.complete size (by decide)
  have header := marker.complete size (by decide)
  obtain ⟨x, cap⟩ := header.capacity (by decide)
  obtain ⟨stub, call⟩ := startVectorInline cap header (by decide)
  obtain ⟨back, shift⟩ := inlineVectorShift call header cap size (by decide)
  obtain ⟨done, last, point, pushed⟩ := returnNullInline shift call header cap size
  have keep := builder.path.keeps.trans pushed.returned.keeps
  exact ⟨t, done, last, ⟨z, out, x, stub, back, header, cap, h.locals.after (header.keeps cap),
    call, shift, point⟩, pushed, h.locals.after keep⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
