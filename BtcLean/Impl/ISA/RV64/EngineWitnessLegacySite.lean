import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalResult
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyInputs

/-!
  # The original RV64 verifier's signing arguments

  Checked claims:
  * The saved receiver identifies the engine and the parsed method.
  * The same engine retains the original selected index and all eight
    words of the stripped transaction header.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w y b d z r x j : State}

/-- The live base verifier's source words and code at the removal call. -/
structure LegacySite (m : Memory) (i : Nat) (method : UInt8) (j : State) : Prop where
  /-- The original transaction and code remain live. -/
  kept : Core.Heap.Preserved live old 296 m j.mem
  /-- The saved word points eight bytes into the verifier. -/
  pointer : readLE j.mem (removalSP + 168) 8 = checkSigSP + 440
  /-- The embedded verifier points to the caller's engine. -/
  engine : readLE j.mem (checkSigSP + 440) 8 = window 0
  /-- This is the final byte parsed from the signature. -/
  hashType : (readLE j.mem (checkSigSP + 440 + 104) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The engine names the original selected input. -/
  index : readLE j.mem (window 0 + 72) 8 = word i
  /-- Each transaction word is the one copied by the constructor. -/
  words : ∀ k, k < 8 → readLE j.mem (window 0 + 8 + word (8 * k)) 8 =
    readLE m (0x2000 + word (8 * k)) 8
  /-- The original base method remains executable. -/
  code : Loaded live old j.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
    (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)

/-- The constructor's transaction words and the embedded verifier's
fields remain available across both stack reservations. -/
theorem RemovalCall.site (call : RemovalCall m h signature t x j) (step : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (ok : z.regs 13 = 0) :
    LegacySite m i method j := by
  obtain ⟨start, _, vm, _, _, _, _, kind⟩ := route.receiver copy built back run ok
  have keep := ((entry.kept.trans (built.kept back choice run)).trans copy.kept).trans
    (route.kept.trans (step.kept.trans call.kept))
  have fixed := copy.fixed built back choice run entry
  rw [← start.2.2.2.2.2] at fixed
  have next : FromConstructor m i sig h x.mem :=
    fixed.after (fun _ _ read => step.frame _ _
      (read.apart (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))))
  have done : FromConstructor m i sig h j.mem :=
    next.after (fun _ _ read => call.frame _ _
      (read.apart (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))))
  rw [start.2.2.2.2.1, entry.engine] at vm
  rw [start.2.2.2.2.1] at kind
  refine ⟨keep, ?_, ?_, ?_, done.transaction.1, done.transaction.2, step.code.after call.kept⟩
  · rw [call.saved, step.receiver, start.2.2.2.2.1]
    decide
  · rw [call.frame, step.frame]
    · exact vm
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [call.frame, step.frame]
  · exact kind
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
