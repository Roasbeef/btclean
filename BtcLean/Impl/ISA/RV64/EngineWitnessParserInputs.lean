import BtcLean.Impl.ISA.RV64.EngineWitnessParserPath

/-!
  # The selected slices at RV64 byte parser entry

  Checked claims:
  * Both actual byte pointers name nonempty, bounded data from the
    original scriptSig and remain readable.
  * The selected zero flags, fixed engine fields and script headers
    survive both prologues.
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

variable {body : TxBody} {input : TxIn}

open BtcLean.Impl.ISA.Scan (Framed)

/-- Both frames leave protected caller memory unchanged. -/
theorem ParserPath.kept (route : ParserPath s out) :
    Core.Heap.Preserved live old 296 s.mem out.mem :=
  fun _ _ span gap => route.frame _ _ (outside (by decide) (by decide) span gap)

/-- The fixed fields survive the parser stack traffic. -/
theorem ParserPath.fixed (route : ParserPath s out)
    (held : FromConstructor m i sig h s.mem) : FromConstructor m i sig h out.mem := by
  apply held.after
  intro x n read
  exact route.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The actual parser runs with the original zero script flags. -/
theorem ParserPath.flags (route : ParserPath s out) (run : BaseVerifier sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a) :
    readLE out.mem (out.regs 16 + 0) 4 = 0 := by
  obtain ⟨_, _, _, popped, _⟩ := run.path
  rw [route.args.2.1, run.engine, route.frame _ _ (separate (by decide) (by decide) (by decide))]
  have away : DisjointRead checkSigPopSP 1240 (window 0 + 0) 4 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (window 0 + 0) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [run.read away depth, ← popped.read away depth]
  exact (popped.legacy call).2.1

/-- The passed slice still points to the original, nonempty script payload. -/
def ParserSlice (m heap : Memory) (ptr len : Word) (bytes : List UInt8) : Prop :=
  len = word bytes.length ∧ PayloadView permissions live m old ptr bytes ∧
  (∀ j (hj : j < bytes.length), heap (ptr + word j) = bytes[j].toBitVec) ∧
  0 < bytes.length ∧ bytes.length ≤ 520

/-- At the byte parser x10 holds the key pointer and x13 the full
signature pointer, including the byte that selects the hash type. -/
theorem ParserPath.inputsFrom {init : Nat → Word} (route : ParserPath s out)
    (run : BaseVerifier sig signature key a s)
    (call : CheckSigCallFrom m init sig h signature key z a)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice m out.mem (out.regs 10) (out.regs 11) key.data ∧
    ParserSlice m out.mem (out.regs 13) (out.regs 14) signature.data := by
  have saved := (run.keptFrom call).trans route.kept
  obtain ⟨_, _, _, _, _, first, second, _⟩ := call
  obtain ⟨_, _, data, len, _, ptr, n, _⟩ := route.args
  have keySize := unlock.bounds key (by simp)
  have sigSize := unlock.bounds signature (by simp)
  have pk := second.2.2 keySize.1
  have sb := first.2.2 sigSize.1
  rw [data, len, ptr, n, run.publicKey.1, run.signatureWords.1]
  exact ⟨⟨run.publicKey.2.1, pk, pk.after saved, keySize⟩,
    run.signatureWords.2.1, sb, sb.after saved, sigSize⟩

/-- The original caller passes the same two nonempty slices to the parser. -/
theorem ParserPath.inputs (route : ParserPath s out) (run : BaseVerifier sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice m out.mem (out.regs 10) (out.regs 11) key.data ∧
    ParserSlice m out.mem (out.regs 13) (out.regs 14) signature.data :=
  route.inputsFrom run call unlock

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
