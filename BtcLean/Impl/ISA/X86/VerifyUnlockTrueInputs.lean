import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerFilled

/-!
  # The successful x86-64 CHECKSIG path frees both inputs

  EQUALVERIFY released its one-byte result before calling the
  signature checker. The active reader, array and operand ranges
  establish exactly where one byte can be allocated next.

  Checked claims:
  * The earlier comparison released the requested result slot.
  * The key and signature are popped in order, leaving the caller's array empty.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The original matched-key route includes a real deletion of the
comparison byte. Its allocation misses the reader, array, both inputs
and every other live byte. -/
theorem CheckerExit.resultSpace
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep) :
    DataAllocation (releaseLive array [(ptr, signature), (address, key)])
      permissions (payload 2) 1 ∧
    ∃ target s checked after start item back,
      BoundSigCall hash signature key array ptr address v u target s ∧
      PassedEqual hash signature key array ptr address v u checked ∧
      SigLoop hash array [(ptr, signature), (address, key)] checked after ∧
      SigAt hash array [(ptr, signature), (address, key)] after start target ∧
      BooleanResult hash signature key array ptr address v u item ∧
      BooleanRelease signature key array ptr address item back ∧
      CheckedTrace permissions back checked := by
  obtain ⟨target, s, bound, _, _⟩ := h.preserved
  obtain ⟨checked, after, start, pass, loop, last⟩ := bound.start.via
  obtain ⟨item, back, placed, freed, path⟩ := pass.via
  exact ⟨freed.fresh, target, s, checked, after, start, item, back, bound, pass, loop,
    last, placed, freed, path⟩

/-- The true checker result has passed both input releases. Only
the reader, the empty four-slot allocation and the caller remain. -/
structure TrueInputs (hash signature key : List UInt8) (ptr address array : Word)
    (v u done t : State) (copy : CheckerCopy)
    (deep : Bool := false) : Prop where
  /-- The helper wrote a true bit in the interpreter's frame. -/
  start : CheckerExit hash signature key ptr address array v u done copy true deep
  /-- The key is released before the signature at the linked sites. -/
  via : ∃ first,
    InputRelease done (array + 24) address (coreAMD64EvalScriptBase + 13778) key.length 3 first ∧
    InputRelease first array ptr (coreAMD64EvalScriptBase + 13830) signature.length 14 t
  /-- The physical array remains allocated with no occupied elements. -/
  head : Core.Output.Header t.mem (sp + 1984#64) array array (array + 96#64)
  /-- The calling frames are intact. -/
  caller : Caller t.mem
  /-- The interpreter frame and external source are untouched. -/
  reads : ComparedReads done.mem t.mem

/-- Both deallocation calls return to the original interpreter and
the signature result byte remains present at the second return. -/
theorem CheckerExit.trueInputs
    (h : CheckerExit hash signature key ptr address array v u done copy true deep)
    (size : hash.length = 20) :
    ∃ t, TrueInputs hash signature key ptr address array v u done t copy deep := by
  obtain ⟨first, one⟩ := h.popKey size
  obtain ⟨t, two⟩ := h.popSignature size one
  exact ⟨t, h, ⟨first, one, two⟩, two.header (one.header h.stack.header),
    two.caller (one.caller h.caller),
    fun a k safe => (two.reads.1 a k safe).trans (one.reads.1 _ _ safe),
    fun off k fit => (two.reads.2 off k fit).trans (one.reads.2 _ _ fit)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
