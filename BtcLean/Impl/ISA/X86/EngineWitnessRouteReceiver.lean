import BtcLean.Impl.ISA.X86.EngineWitnessRouteInputs

/-!
  # The two x86-64 CHECKSIG calls retain their operands

  Checked claims:
  * Both calls preserve the receiver and both script arguments.
  * The full transaction projection remains at the original engine.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r : State}

/-- The selected engine and the program fields survive both calls. -/
theorem Routed.fixed (route : Routed q r) (copy : Copied signature d q)
    (built : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    FromConstructor m i sig h r.mem :=
  (copy.fixed built back choice run entry).after (fun _ _ read => route.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- Both the public key and the full signature bytes agree with
the original parser arguments on either path. -/
theorem Routed.slices (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice r.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice r.mem (out.regs 7) (out.regs 6) signature.data := by
  have frame := route.frame
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := issueSP)
    (count := 736)
    unlock (separate (by decide) (by decide) (by decide))
  obtain ⟨pk, sb⟩ := copy.slices built back choice run entry unlock
  exact ⟨⟨pk.1, pk.2.1, fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩,
    sb.1, sb.2.1, fun j hj => (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩

/-- The actual eight-word transaction header and both arrays of
records and script bytes survive both real calls. -/
theorem Routed.transaction (route : Routed q r) (copy : Copied signature d q)
    (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt r.mem (window 0 + 8) i body := by
  have before := entry.kept.trans ((built.kept back choice run).trans copy.kept)
  have hold := transactionKept (before.trans route.kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  exact (route.fixed copy built back choice run entry).moved tx hold

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
