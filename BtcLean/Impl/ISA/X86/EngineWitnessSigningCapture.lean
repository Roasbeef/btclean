import BtcLean.Impl.ISA.X86.EngineWitnessSigningInvoke

/-!
  # The saved closure in caller memory

  Checked claims:
  * All three closure fields, the result pointer and the real
    return address follow from the checked writes. None of the
    stores changes the working message.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Impl.Btcd.RiscV (readLE_store32)

/-- The four stores from the ordinary signing caller lie in its
temporary area. Only the final CALL writes below the transaction. -/
theorem SigningInvocation.held (call : SigningInvocation g x) :
    SigningHeld g.mem x.mem := by
  intro a n below above _
  have link : DisjointRead signingSP 8 a n :=
    below.storeField (shaScratch signingSP) 8 (by omega)
  rw [call.mem, signingCallMemory, link.read_store, signingTag, signingClosure]
  erw [(above.storeField 88 4 (by decide)).read_store,
    (above.storeField 80 8 (by decide)).read_store,
    (above.storeField 72 8 (by decide)).read_store,
    (above.storeField 96 8 (by decide)).read_store]

/-- The call argument names the callback, followed by the working
header and the low four bytes of the original method. The active
stack also names the return continuation and the result buffer. -/
def SigningCapture (method : UInt8) (x : State) : Prop :=
  readLE x.mem (x.regs 0) 8 = btcdAMD64CalcSignatureHashFuncBase ∧
  readLE x.mem (x.regs 0 + 8) 8 = signingSP + 72 ∧
  (readLE x.mem (x.regs 0 + 16) 4).truncate 32 = method.toUInt32.toBitVec ∧
  readLE x.mem (x.regs 4) 8 = btcdAMD64CalcSignatureHashBase + 668 ∧
  readLE x.mem (x.regs 4 + 232) 8 = singlePtr

/-- Reading the five values from the reached stack recovers
the measured captures and both saved caller words. -/
theorem SigningInvocation.capture (call : SigningInvocation g x)
    (tag : (readLE g.mem (signingSP + 280) 4).truncate 32 = method.toUInt32.toBitVec) :
    SigningCapture method x := by
  rw [SigningCapture, call.arg, call.caller.1, call.mem, signingCallMemory]
  refine ⟨?_, ?_, ?_, readLE_store64 _ _ _, ?_⟩
  all_goals rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  all_goals simp (disch := decide) only [signingTag, signingClosure, BitVec.add_assoc,
    BitVec.reduceAdd, DisjointRead.read_field, tag]
  all_goals first | exact Scan.read_eight _ _ _ | (erw [readLE_store32]; simp)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
