import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigBase

/-!
  # The selected input at the RV64 base verifier constructor

  Checked claims:
  * The linked call retains the input memory across both clear loops.
  * Both slices point to the exact bytes returned by the two checked pops.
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

/-- The constructor call belongs to the checked execution at
the selected opcode with both linked pop returns included. -/
theorem BaseVerifier.trace (run : BaseVerifier sig signature key a t) :
    CheckedTrace permissions a t := by
  obtain ⟨_, _, _, popped, ready, init, last, _⟩ := run.path
  exact ((popped.trace.trans ready.1).trans init.1).trans last

/-- From the opcode entry to the constructor only its reserved
stack range and the main stack depth can change. -/
theorem BaseVerifier.read (run : BaseVerifier sig signature key a t)
    (away : DisjointRead checkSigPopSP 1240 x n) (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE t.mem x n = readLE a.mem x n := by
  obtain ⟨s, _, _, popped, ready, init, _, mem⟩ := run.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heap⟩ := ready
  rw [mem, init.2.2.2 _ _ (away.storeField 568 592 (by decide)), heap]
  exact (signatureSaved_framed s.mem checkSigSP _ _ _ _ _
    (away.storeField 496 64 (by decide))).trans (popped.read away depth)

/-- All protected parts of the initial memory retain their bytes. -/
theorem BaseVerifier.kept (run : BaseVerifier sig signature key a t)
    (call : CheckSigCall m i sig h signature key z a) :
    Core.Heap.Preserved live old 296 m t.mem := by
  apply call.2.1.2.2.kept.trans
  intro x n held gap
  exact run.read (outside (by decide) (by decide) held gap)
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))

/-- The bytes at the two incoming slice pointers are exactly the
selected unlocking key and signature, in argument order. -/
theorem BaseVerifier.contents (run : BaseVerifier sig signature key a t)
    (call : CheckSigCall m i sig h signature key z a) :
    (∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec) ∧
    ∀ j (hj : j < signature.data.length),
      t.mem (t.regs 13 + word j) = signature.data[j].toBitVec := by
  have saved := run.kept call
  obtain ⟨_, _, _, _, _, first, second, _⟩ := call
  rw [run.publicKey.1, run.signatureWords.1]
  exact ⟨fun _ h => (second.2.2 (by omega)).after saved _ h,
    fun _ h => (first.2.2 (by omega)).after saved _ h⟩

/-- For every represented matching input, the checked legacy path
passes its two unlocking slices to newBaseSigVerifier. The theorem
stops at the linked callee address, before signature parsing. -/
theorem baseVerifier (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThrough i count sig h signature key fun a =>
      ∃ t, BaseVerifier sig signature key a t ∧
        (∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec) ∧
        ∀ j (hj : j < signature.data.length),
          t.mem (t.regs 13 + word j) = signature.data[j].toBitVec := by
  apply CheckSigThrough.continueWith (checkSigPopped valid fit unlock size same)
  rintro z a call code ⟨s, popped⟩
  obtain ⟨t, run⟩ := popped.invoke call code unlock
  exact ⟨t, run, run.contents call⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
