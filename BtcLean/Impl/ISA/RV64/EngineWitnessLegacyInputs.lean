import BtcLean.Impl.ISA.Spend.LegacyVerifierFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyMethod

/-!
  # The embedded RV64 base verifier keeps the selected inputs

  The new method receives the base verifier eight bytes into the
  original object. Its engine and all four slices retain their
  previous contents across the one saved link.

  Checked claims:
  * Reading the receiver through the base-method argument still
    selects the actual transaction, input and signature operands.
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

variable {y b d z r x : State}

/-- The original receiver still points to the same engine and
transaction tables after setting up the base method's frame. -/
theorem LegacyMethod.transaction (call : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    TxFixture.BodyAt x.mem (readLE r.mem (r.regs 10 + 8) 8 + 8) i body := by
  have held := ((built.kept back choice run).trans copy.kept).trans (route.kept.trans call.kept)
  have hold := transactionKept (entry.kept.trans held)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  obtain ⟨start, _, engine, _⟩ := route.receiver copy built back run ok
  rw [engine, entry.engine]
  have fixed := copy.fixed built back choice run entry
  rw [← start.2.2.2.2.2] at fixed
  have next : FromConstructor _ i sig h x.mem :=
    fixed.after (fun _ _ read => call.frame _ _
      (read.apart (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))))
  exact next.moved tx hold

/-- The base-method pointer selects the same verifier, including
the selected transaction index and all four byte slices. -/
theorem LegacyMethod.inputs (call : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0)
    (arg : LegacyVerifier.At r.mem (r.regs 10) body i h signature.data key.data method) :
    LegacyVerifier.At x.mem (x.regs 10 - 8) body i h signature.data key.data method := by
  obtain ⟨start, _, vm, raw, der, _, code, _⟩ := route.receiver copy built back run ok
  obtain ⟨pub, full⟩ := route.slices copy built back choice run entry ok
  have gap {ptr n : Word} {bytes : List UInt8}
      (slice : ParserSlice (verifierMemory body i input sig h) r.mem ptr n bytes) :
      DisjointRead methodSP 8 ptr bytes.length :=
    outside (by decide) (by decide) slice.2.1.backing slice.2.1.outside
  rw [call.receiver, BitVec.add_sub_cancel]
  refine arg.after call.frame ?_ ?_ (gap full) ?_ (gap pub) ?_
    (call.transaction route copy built back choice run entry bounds selected script unlock size ok)
  · rw [start.2.2.2.2.1]
    exact separate (by decide) (by decide) (by decide)
  · rw [vm, entry.engine]
    exact separate (by decide) (by decide) (by decide)
  · have ptr : readLE r.mem (r.regs 10 + 40) 8 = readLE r.mem (r.regs 10 + 16) 8 := by
      simpa only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] using
        der.1.trans raw.1.symm
    rw [ptr, List.length_dropLast]
    have away := (gap full).field 0 (signature.data.length - 1) (by omega)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using away
  have addr : readLE r.mem (r.regs 10 + 88) 8 = 0x9000 := by
    simpa only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] using code.1
  rw [addr, keyHashLength size]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
