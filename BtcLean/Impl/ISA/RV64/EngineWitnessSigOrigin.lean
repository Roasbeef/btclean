import BtcLean.Impl.ISA.RV64.EngineWitnessSigRetained

/-!
  # The empty stack before RV64 CHECKSIG publishes a result

  Checked claims:
  * All live handler reads except the main depth remain intact.
  * The original engine fields, empty stack and dispatcher link
    survive both indexed removals and the verifier operations.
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

variable {step b d y z : State}

/-- The verifier continuation sees the original legacy engine, now
with an empty main stack. Its dispatcher link is still available. -/
structure SigOrigin (a e : State) (bits : Word := 0) : Prop where
  /-- The caller can recover the transaction and script bytes. -/
  kept : Core.Heap.Preserved live old 296 a.mem e.mem
  /-- The earlier Step and Execute frames persist. -/
  higher : HashKept a.mem e.mem
  /-- The dispatcher link lies inside the spilled area but survives. -/
  dispatch : readLE e.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690
  /-- Two pops emptied the stack while keeping its allocation. -/
  header : SliceAt e.mem (window 0 + 288) (window 2) 0 1003
  /-- The selected engine has no Taproot context. -/
  legacy : readLE e.mem (window 0 + 424) 8 = 0
  /-- The original script flags remain in the engine. -/
  flags : readLE e.mem (window 0) 4 = bits

/-- The active engine and both caller frames outside the argument
area see only a change in main stack depth. -/
theorem CheckSigPopped.higher (pops : CheckSigPopped sig signature key a s)
    (held : SigRetained s.mem heap) : HashKept a.mem heap := by
  intro x n region gap depth
  have away : DisjointRead checkSigPopSP 1240 x n :=
    gap.storeField (checkSigPopSP.toNat - 0x7000) 1240 (by decide)
  exact (held _ _ region (fun j hj => le_trans (by decide) (gap j hj))).trans
    (pops.read away depth)

/-- The selected parser and constructor copies supply the same
legacy fields to every subsequent continuation preserving local reads. -/
theorem Copied.originWith {init : Nat → Word} {bits : Word} {e : State}
    (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t)
    (off : readLE t.mem (window 0) 4 = bits)
    (call : CheckSigCallFrom m init sig h signature key step a)
    (retain : SigRetained z.mem e.mem) : SigOrigin a e bits := by
  obtain ⟨j, pops, start⟩ := verifier.locals
  have seen := start.trans (.frame parser.frame (by decide) (by decide))
  have keep := (seen.trans (copy.localsWith built back choice run)).retained.trans retain
  have higher := pops.higher keep
  have frame := call.2.1.2.2
  have input := frame.header
  have post := (copy.localsWith built back choice run).retained.trans retain
  refine ⟨pops.kept.trans keep.kept, higher, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [keep.read _ _ (by decide) (by decide), pops.dispatch, frame.links.1]
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans input.1
  · exact (keep.read _ _ (by decide) (by decide)).trans pops.emptyDepth
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans input.2.2
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans frame.fields.2.2.1
  exact (post.read _ _ (by decide) (by decide)).trans off

/-- When the selected parser uses clear flags the caller sees the clear word. -/
theorem Copied.origin {e : State} (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (call : CheckSigCall m i sig h signature key step a)
    (retain : SigRetained z.mem e.mem) : SigOrigin a e := by
  apply copy.originWith built back choice run entry.receiver.context.call entry.path _ call retain
  simpa [entry.engine] using entry.flags

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
