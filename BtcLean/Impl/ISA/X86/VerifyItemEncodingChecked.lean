import BtcLean.Impl.ISA.X86.VerifyItemEncodingAlternate
import BtcLean.Impl.ISA.X86.VerifyItemKeyEncoding
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagChecked

/-!
  # Both encoding outcomes for a matched key with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The independent error selects cleanup and success reaches +685 with both vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- A successful encoding check reaches the virtual call setup
with the same signature, public key, flags and saved registers. -/
structure ItemEncodingSuccess (flags : Script.Flags) (signature key : List UInt8)
    (ptr address array : Word) (s t result : State) : Prop where
  /-- The signature and key calls occur on the same checked trace. -/
  path : NullSignaturePassed flags array s t ∧ KeyEncoded flags array t result
  /-- The signature test accepted. -/
  ok : Script.Interpreter.checkSignatureEncoding flags signature = .ok ()
  /-- Both checked calls lead from the original helper to the return. -/
  trace : CheckedTrace permissions s result
  /-- Both helpers only write in their own frame. -/
  reads : Scan.Framed s.mem result.mem findSP 192
  /-- All saved registers, including the status and mask, are intact. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → result.regs j = s.regs j
  /-- The same two-item stack is available for the next method. -/
  stack : ItemStack permissions live result.mem sp array 4 [(ptr, signature), (address, key)]

/-- The key check after either accepted signature keeps the two slots. -/
theorem NullSignaturePassed.success
    (run : NullSignaturePassed flags array s t)
    (h : ItemEncodingInput flags signature key array ptr address s) (slot : s.regs 12 = array + 24)
    (image : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding s.mem)
    (ok : Script.Interpreter.checkSignatureEncoding flags signature = .ok ()) :
    ∃ result, ItemEncodingSuccess flags signature key ptr address array s t result := by
  obtain ⟨u, passed⟩ := NullSignaturePassed.itemKey run h slot image
  have changes : Scan.Framed s.mem u.mem findSP 192 :=
    fun a n gap => (passed.reads a n gap).trans (run.reads a n gap)
  refine ⟨u, ⟨run, passed⟩, ok, run.trace.trans passed.trace, changes,
    fun j hj => (passed.kept j hj).trans (run.kept j hj), ?_⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro j hj
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 (sp + 1984#64) 24).field j _ hj)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

/-- The original encoding request leads to interpreter cleanup on
the independent DER error, or the second encoding return on success. -/
theorem ItemEncodingInput.checkBoth
    (h : ItemEncodingInput flags signature key array ptr address s)
    (frame : EncodingFrame s.mem) (slot : s.regs 12 = array + 24)
    (script : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (image : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding s.mem) :
    ∃ t result,
      (Script.Interpreter.checkSignatureEncoding flags signature = .ok () ∧
        ItemEncodingSuccess flags signature key ptr address array s t result) ∨
      (Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer ∧
        ItemEncodingFailure flags signature key ptr address array s t result) := by
  by_cases nonempty : signature = []
  · subst nonempty
    obtain ⟨t, run⟩ := h.emptyPassed
    have ok : Script.Interpreter.checkSignatureEncoding flags [] = .ok () := by
      simp [Script.Interpreter.checkSignatureEncoding]
    obtain ⟨u, passed⟩ := NullSignaturePassed.success run h slot image ok
    exact ⟨t, u, .inl ⟨ok, passed⟩⟩
  obtain ⟨t, run, _⟩ := h.signatureReturn nonempty
  cases yes : encodingAccepted flags signature
  · obtain ⟨u, failed⟩ := EncodingReturned.itemCleanup run h frame yes script
    exact ⟨t, u, .inr ⟨by rw [encodingVerdict nonempty, yes]; rfl, failed⟩⟩
  have ok : Script.Interpreter.checkSignatureEncoding flags signature = .ok () := by
    rw [encodingVerdict nonempty, yes]
    rfl
  obtain ⟨u, passed⟩ :=
    NullSignaturePassed.success (EncodingReturned.passed run yes) h slot image ok
  exact ⟨t, u, .inl ⟨ok, passed⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
