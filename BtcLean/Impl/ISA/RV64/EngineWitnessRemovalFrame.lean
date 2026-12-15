import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalCall

/-!
  # The retained signature and script headers on RV64

  Checked claims:
  * The base verifier reads the same script and full signature from
    the embedded receiver, with its original capacities.
  * Both spills retain the outer links and the receiver for use
    after returning from removeSignature.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j : State}

/-- Both slice headers retain all three words across the wrapper's
single store. The pointer adjustment accounts for the verifier tag. -/
theorem LegacyMethod.headers (call : LegacyMethod r x) (start : SigVerifierCall z r)
    (arg : ActiveVerifier r.mem (r.regs 10) t method) :
    SliceAt x.mem (x.regs 10 + 80) 0x9000 25 25 ∧
    SliceAt x.mem (x.regs 10 + 8) (t.regs 13) (t.regs 14) (t.regs 15) := by
  obtain ⟨_, _, raw, _, _, code, _⟩ := arg
  rw [call.receiver, start.2.2.2.2.1]
  rw [start.2.2.2.2.1] at raw code
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have frame := call.frame
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [SliceAt, frame]
  exact ⟨code, raw⟩

/-- The original wrapper link and handler link stay in different
words from the base verifier's two stores. -/
theorem LegacyMethod.saved (call : LegacyMethod r x) (stored : j.mem = removalSetup x.mem
    removalSP x.regs) :
    readLE j.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048 ∧
    readLE j.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68 ∧
    readLE j.mem (removalSP + 168) 8 = x.regs 10 := by
  rw [stored, removalSetup, show removalSP + 0 = removalSP by decide]
  refine ⟨?_, ?_, Scan.read_eight ..⟩
  · rw [DisjointRead.read_store, DisjointRead.read_store, call.handler] <;>
      exact separate (by decide) (by decide) (by decide)
  rw [DisjointRead.read_store, Scan.read_eight, call.link]
  exact separate (by decide) (by decide) (by decide)

/-- The two arguments still have their exact original capacities at
the dispatch into the removal helper. -/
theorem LegacyMethod.arguments (call : LegacyMethod r x) (start : SigVerifierCall z r)
    (arg : ActiveVerifier r.mem (r.regs 10) t method)
    (program : SliceAt x.mem (x.regs 10 + 80) (j.regs 10) (j.regs 11) (j.regs 12))
    (raw : SliceAt x.mem (x.regs 10 + 8) (j.regs 13) (j.regs 14) (j.regs 15)) :
    (j.regs 10 = 0x9000 ∧ j.regs 11 = 25 ∧ j.regs 12 = 25) ∧
    (j.regs 13 = t.regs 13 ∧ j.regs 14 = t.regs 14 ∧ j.regs 15 = t.regs 15) := by
  obtain ⟨pk, sig⟩ := call.headers start arg
  exact ⟨⟨program.1.symm.trans pk.1, program.2.1.symm.trans pk.2.1,
    program.2.2.symm.trans pk.2.2⟩, raw.1.symm.trans sig.1, raw.2.1.symm.trans sig.2.1,
    raw.2.2.symm.trans sig.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
