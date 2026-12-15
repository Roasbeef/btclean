import BtcLean.Impl.ISA.Spend.LegacyVerifierFrame
import BtcLean.Impl.ISA.X86.EngineWitnessLegacyMethod

/-!
  # The transaction and signing arguments at baseSigVerifier.Verify

  Checked claims:
  * The represented transaction survives the frame and the linked call.
  * The embedded receiver selects the original public key and signature
    bytes, script and stored hash type.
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

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x : State}

/-- The engine and its transaction header, inputs and outputs remain
installed at the same location after both wrapper stores. -/
theorem LegacyMethod.transaction (call : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt x.mem (window 0 + 8) i body := by
  have before := entry.kept.trans ((built.kept back choice run).trans copy.kept)
  have hold := transactionKept ((before.trans route.kept).trans call.kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := route.fixed copy built back choice run entry
  have next := fixed.after (fun _ _ read => call.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  exact next.moved tx hold

/-- The outer verifier sits eight bytes before the actual base
argument and still contains the transaction pointer and signing data. -/
theorem LegacyMethod.inputs (call : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : q.regs 7 = 0)
    (arg : LegacyVerifier.At r.mem (r.regs 0) body i h signature.data key.data method) :
    LegacyVerifier.At x.mem (x.regs 0 - 8) body i h signature.data key.data method := by
  obtain ⟨start, _, _, fields⟩ := route.receiver copy built back choice run ok
  simp only [VerifierFields, BitVec.add_assoc, BitVec.reduceAdd] at fields
  obtain ⟨engine, raw, der, pub, code, _⟩ := fields
  have zero (a : Word) : a + 0 = a := BitVec.add_zero a
  have ptr : readLE r.mem (r.regs 0 + 16) 8 = out.regs 7 := by simpa only [zero] using! raw.1
  have short : readLE r.mem (r.regs 0 + 40) 8 = out.regs 7 := by simpa only [zero] using! der.1
  have keyPtr : readLE r.mem (r.regs 0 + 64) 8 = out.regs 0 := by simpa only [zero] using! pub.1
  have scriptPtr : readLE r.mem (r.regs 0 + 88) 8 = 0x9000 := by simpa only [zero] using! code.1
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := methodSP) (count := 32)
    unlock (separate (by decide) (by decide) (by decide))
  rw [entry.engine] at engine
  rw [call.receiver, BitVec.add_sub_cancel]
  apply arg.after call.frame
  · rw [start.2.1]
    exact separate (by decide) (by decide) (by decide)
  · rw [engine]
    exact separate (by decide) (by decide) (by decide)
  · rw [ptr]
    exact sg
  · rw [short, List.length_dropLast]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      sg.field 0 (signature.data.length - 1) (by omega)
  · rw [keyPtr]
    exact kg
  · rw [scriptPtr, keyHashLength size]
    exact separate (by decide) (by decide) (by decide)
  rw [engine]
  exact call.transaction route copy built back choice run entry bounds selected script unlock size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
