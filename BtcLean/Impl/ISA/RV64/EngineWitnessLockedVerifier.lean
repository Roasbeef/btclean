import BtcLean.Impl.ISA.RV64.EngineWitnessLockedCheckSig
import BtcLean.Impl.ISA.RV64.EngineWitnessBaseVerifier

/-!
  # The selected RV64 engine at the CHECKSIG constructor call

  Checked claims:
  * The CHECKSIG prologue and the two pops preserve the original
    transaction and the locking separator.
  * The verifier receives the engine with script index one, both
    script headers and all fixed fields of the constructor.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The two pops, legacy selection and object preparation all preserve
the fixed fields. The active index from the CHECKSIG call is still one. -/
theorem BaseVerifier.fixed (run : BaseVerifier sig signature key a t)
    (call : CheckSigCall m i sig h signature key z a) (held : FromConstructor m i sig h a.mem) :
    FromConstructor m i sig h t.mem ∧ readLE t.mem (window 0 + 152) 8 = 1 := by
  constructor
  · apply held.after
    intro x n read
    refine run.read (read.apart ?_ ?_) read.away.2.2.1
    all_goals exact separate (by decide) (by decide) (by decide)
  exact (run.read (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans call.2.1.2.2.fields.1

/-- A matched CHECKSIG invocation reaches the linked legacy constructor
with the same engine. No signature verification result is required. -/
theorem baseVerifierHolding (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ t, BaseVerifier sig signature key a t ∧ FromConstructor m i sig h t.mem ∧
        readLE t.mem (window 0 + 152) 8 = 1 := by
  apply CheckSigThroughIn.continueWith (checkSigHolding valid fit unlock size same ok)
  intro z a call code held
  obtain ⟨u, first⟩ := call.removeKey code
  obtain ⟨s, popped⟩ := first.removeSignature call code
  obtain ⟨t, run⟩ := popped.invoke call code unlock
  exact ⟨t, run, run.fixed call held⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
