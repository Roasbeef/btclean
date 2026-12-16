import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInvoke

/-!
  # Values read through the double-hash argument

  Checked claims:
  * The returned buffer pointer and outer link survive the captures.
  * The actual argument names the callback, working message and method.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {x : State}

/-- Closure setup writes only the reserved temporary and the result slot. -/
theorem SigningInvocation.held (call : SigningInvocation b x) :
    SigningHeld b.mem x.mem := by
  intro addr n _ above _
  rw [call.mem, signingTag]
  erw [(above.storeField 88 4 (by decide)).read_store]
  exact signingClosure_frame _ _ (above.storeField 72 32 (by decide))

/-- The callback and both captures are indexed from x10. The two
saved caller words are indexed from the live stack pointer. -/
def SigningCapture (method : UInt8) (x : State) : Prop :=
  readLE x.mem (x.regs 10) 8 = btcdRV64CalcSignatureHashFuncBase ∧
  readLE x.mem (x.regs 10 + 8) 8 = signingSP + 72 ∧
  (readLE x.mem (x.regs 10 + 16) 4).truncate 32 = method.toUInt32.toBitVec ∧
  readLE x.mem (x.regs 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
  readLE x.mem (x.regs 2 + 232) 8 = singlePtr

/-- Reading all five stack fields gives the original verifier link,
fresh result and three measured closure entries. -/
theorem SigningInvocation.capture (call : SigningInvocation b x)
    (link : readLE b.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76)
    (tag : (readLE b.mem (signingSP + 272) 4).truncate 32 = method.toUInt32.toBitVec) :
    SigningCapture method x := by
  rw [SigningCapture, call.mem, call.arg, call.caller.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [signingTag, signingClosure, BitVec.add_assoc,
      BitVec.reduceAdd, DisjointRead.read_field]
  · exact Scan.read_eight _ _ _
  · exact Scan.read_eight _ _ _
  · erw [readLE_store32]
    simpa using tag
  · iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact link
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
