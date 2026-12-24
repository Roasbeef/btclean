import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedResources
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodEmpty

/-!
  # Consuming both verified operands

  The helper reports success for both Boolean results. The interpreter
  releases the operands before reading the Boolean it must publish.

  Checked claims:
  * The checked deletes use the key and signature in order.
  * The verifier and conditional saved stack remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

/-- The successful helper proceeds to the exact public key deletion
and resumes the original interpreter at +13778. -/
theorem VerifiedExit.popKey
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok)
    (size : hash.length = 20) :
    ∃ first, InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778)
      key.length 3 first := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  obtain ⟨top, tls, df, bp, script⟩ := h.frame
  have item : Core.Output.Holds done.mem (array + 24) address (address + word key.length) key :=
    h.stack.storage.1 1 (by simp)
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13704 74
  have fetch := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← key_eq] at text fetch
  have run := Eval.Checker.popKey (f := done.flags) (fs := done.fsBase) text fetch rfl
    top bp (by rw [h.result.1]; rfl) h.main h.stack.header item.1 h.resources.1.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.stack.storage.2.2.1.2.1 (h.stack.apart (held (by decide)))
    (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13704#64 + 0 = done.pc from h.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) df script tls del

/-- The shortened main stack supplies the signature allocation
to the second delete, leaving the four-slot array empty. -/
theorem VerifiedExit.popSignature
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok)
    (size : hash.length = 20)
    (one : InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778)
      key.length 3 first) :
    ∃ second, InputRelease first array ptr (coreAMD64EvalScriptBase + 13830)
      signature.length 14 second := by
  obtain ⟨image, del⟩ := (h.source.after one.reads.1).inputCode size
  have main := popStack (items := [(ptr, signature)]) (ptr := address) (bytes := key)
    h.stack (by simp) one.mem
  have item : Core.Output.Holds first.mem array ptr (ptr + word signature.length) signature := by
    simpa using main.storage.1 0 (by simp)
  have arg := (one.reads.2 160 8 (by decide)).trans h.main
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13778 52
  have fetch := region_span ex (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have run := Eval.Checker.popSignature (f := first.flags) (fs := first.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.stack arg main.header item.1 h.resources.2.1.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    main.storage.2.2.1.2.1 (main.apart (held (by decide))) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13778#64 + 0 = first.pc from one.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) one.direction one.regs.2.2 one.tls del

/-- Both payload releases finish with the main array empty and
the caller's optional saved pair unchanged. -/
structure VerifiedInputs (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done t : State) (ok : Bool) : Prop where
  /-- These are the same operands supplied to the original checker. -/
  start : VerifiedExit flags hash signature key ptr address array origin target u z done ok
  /-- Both exact release paths are present in their actual order. -/
  via : ∃ first,
    InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778) key.length 3 first ∧
    InputRelease first array ptr (coreAMD64EvalScriptBase + 13830) signature.length 14 t
  /-- The original physical allocation has zero occupied slots. -/
  head : Core.Output.Header t.mem (sp + 1984#64) array array (array + 96#64)
  /-- Both caller frames are live. -/
  caller : Original flags signature key origin t.mem
  /-- The interpreter frame and all external reads remain intact. -/
  reads : ComparedReads done.mem t.mem

/-- Both verifier results release the key first and signature second.
The two releases leave the physical array empty. -/
theorem VerifiedExit.consume
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok)
    (size : hash.length = 20) :
    ∃ t, VerifiedInputs flags hash signature key ptr address array origin target u z done t ok := by
  obtain ⟨first, one⟩ := h.popKey size
  obtain ⟨t, two⟩ := h.popSignature size one
  exact ⟨t, h, ⟨first, one, two⟩, two.header (one.header h.stack.header),
    releasedCaller two (releasedCaller one h.caller.1),
    fun a k safe => (two.reads.1 a k safe).trans (one.reads.1 _ _ safe),
    fun off k fit => (two.reads.2 off k fit).trans (one.reads.2 _ _ fit)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
