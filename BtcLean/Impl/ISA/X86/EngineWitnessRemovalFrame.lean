import BtcLean.Impl.ISA.X86.EngineWitnessRemovalInputs

/-!
  # The signer in the reached removal state

  Checked claims:
  * Both call frames leave the selected transaction and its live
    receiver, script, signature, prefix, key and method intact.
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

variable {x j : State}

/-- The engine and its transaction header, inputs and outputs remain
installed after both calls and their prologue stores. -/
theorem RemovalEntry.transaction (invoke : RemovalEntry r x j)
    (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt j.mem (window 0 + 8) i body := by
  have frame := invoke.frame step
  have kept : Core.Heap.Preserved live old 296 r.mem j.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  have before := entry.kept.trans ((built.kept back choice run).trans copy.kept)
  have hold := transactionKept ((before.trans route.kept).trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := route.fixed copy built back choice run entry
  have next := fixed.after (fun _ _ read => frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  exact next.moved tx hold

/-- The assembly calling removeSignature preserves the transaction
pointer and all four actual slices of the legacy verifier. -/
theorem RemovalEntry.signing (invoke : RemovalEntry r x j)
    (step : LegacyMethod r x)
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
    LegacyVerifier.At j.mem (r.regs 0) body i h signature.data key.data method := by
  obtain ⟨start, _, _, fields⟩ := route.receiver copy built back choice run ok
  simp only [VerifierFields, BitVec.add_assoc, BitVec.reduceAdd] at fields
  obtain ⟨engine, raw, der, pub, code, _⟩ := fields
  have zero (a : Word) : a + 0 = a := BitVec.add_zero a
  have ptr : readLE r.mem (r.regs 0 + 16) 8 = out.regs 7 := by simpa only [zero] using! raw.1
  have short : readLE r.mem (r.regs 0 + 40) 8 = out.regs 7 := by simpa only [zero] using! der.1
  have keyPtr : readLE r.mem (r.regs 0 + 64) 8 = out.regs 0 := by simpa only [zero] using! pub.1
  have scriptPtr : readLE r.mem (r.regs 0 + 88) 8 = 0x9000 := by simpa only [zero] using! code.1
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := removalSP) (count := 200)
    unlock (separate (by decide) (by decide) (by decide))
  rw [entry.engine] at engine
  apply arg.after (invoke.frame step)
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
  exact invoke.transaction step route copy built back choice run entry bounds
    selected script unlock size

/-- Interpreting the actual program and complete signature arguments
with Script's deletion rule yields the expected signing code. -/
theorem RemovalInputs.code (inputs : RemovalInputs out j h signature) (size : h.length = 20) :
    Script.findAndDelete (ShaReply.argument j.mem (j.regs 0) (j.regs 3))
      (Script.pushEncoding (ShaReply.argument j.mem (j.regs 7) (j.regs 6))) =
      keyHashCode h signature.data := by
  have len : j.regs 3 = word (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    exact inputs.program.2.1
  rw [ShaReply.reads len ((keyHashLength size).le.trans_lt (by decide)) inputs.bytes,
    ShaReply.reads inputs.full.1 (inputs.full.2.2.2.2.trans_lt (by decide)) inputs.full.2.2.1]
  exact findAndDelete_keyHashCode size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
