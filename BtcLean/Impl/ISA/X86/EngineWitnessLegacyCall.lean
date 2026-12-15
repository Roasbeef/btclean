import BtcLean.Impl.ISA.Spend.LegacyVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierClassified

/-!
  # The x86-64 legacy signature verifier receiver

  Checked claims:
  * The current receiver identifies the selected transaction and input.
  * The two signature slices, key and active program contain the
    original bytes and the method is the signature's last byte.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {s t u v w y out result b d q r : State}
variable {body : TxBody} {input : TxIn} {method : UInt8}

/-- At the linked signature verifier call, the four slice headers,
engine pointer and low 32 bits of the method identify the original
signing inputs in the selected transaction. -/
theorem Routed.legacy (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : KeyParserEntry (verifierMemory body i input sig h) body i sig h
      signature key s v out t result method)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : q.regs 7 = 0) :
    LegacyVerifier.At r.mem (r.regs 0) body i h signature.data key.data method := by
  have parser := entry.encoding.parser
  obtain ⟨_, _, tag, fields⟩ := route.receiver copy built back choice run ok
  obtain ⟨pk, full⟩ := route.slices copy built back choice run parser unlock
  have sigBound := full.2.2.2.2.trans_lt (by decide : 520 < 2 ^ 64)
  have keyBound := pk.2.2.2.2.trans_lt (by decide : 520 < 2 ^ 64)
  simp only [VerifierFields, BitVec.add_assoc, BitVec.reduceAdd] at fields
  obtain ⟨engine, raw, der, pub, code, value⟩ := fields
  have zero (x : Word) : x + 0 = x := BitVec.add_zero x
  rw [parser.engine] at engine
  refine ⟨tag, ?_, ?_, ?_, ?_, ?_, ?_, ?_, entry.encoding.last⟩
  · rw [engine]
    exact route.transaction copy built back choice run parser bounds selected script unlock size
  · rw [engine]
    exact (route.fixed copy built back choice run parser).transaction.1
  · exact TxRead.readSlice (by simpa only [zero] using! raw.1)
      (raw.2.1.trans full.1) sigBound full.2.2.1
  · exact LegacyVerifier.readPrefix (by simpa only [zero] using! der.1)
      (der.2.1.trans full.prefix) sigBound full.2.2.1
  · exact TxRead.readSlice (by simpa only [zero] using! pub.1)
      (pub.2.1.trans pk.1) keyBound pk.2.2.1
  · have len := keyHashLength size
    apply TxRead.readSlice rfl _ (len.le.trans_lt (by decide))
      (route.program copy built back choice run parser size ok)
    rw [len]
    exact code.2.1
  · refine value.trans ?_
    exact BitVec.setWidth_setWidth_of_le method.toBitVec (by decide : 32 ≤ 64)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
