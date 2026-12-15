import BtcLean.Impl.ISA.Spend.LegacyVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRejected

/-!
  # The live RV64 legacy verifier receiver

  The successful parser branch passes x10 to the signature method.
  Its four slice headers, receiver pointer and method were copied
  from that same execution.

  Checked claims:
  * The receiver identifies both the original transaction and input.
  * Each slice has the exact length and contents for the legacy check.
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

variable {y b d z r : State}

/-- The signature method receives all four slices, the selected
transaction and input index, and the original hash-type byte. -/
theorem Routed.legacy (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : KeyParserEntry (verifierMemory body i input sig h) body i sig h
      signature key a s t u out method)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    LegacyVerifier.At r.mem (r.regs 10) body i h signature.data key.data method := by
  have parser := entry.encoding.parser
  obtain ⟨call, tag, vm, raw, der, _, code, value⟩ := route.receiver copy built back run ok
  obtain ⟨pk, full⟩ := route.slices copy built back choice run parser ok
  have sigBound := full.2.2.2.2.trans_lt (by decide : 520 < 2 ^ 64)
  have keyBound := pk.2.2.2.2.trans_lt (by decide : 520 < 2 ^ 64)
  refine ⟨tag, route.transaction copy built back choice run parser bounds selected script
    unlock size ok, ?_, TxRead.readSlice rfl full.1 sigBound full.2.2.1, ?_,
    TxRead.readSlice rfl pk.1 keyBound pk.2.2.1, ?_, value, entry.encoding.last⟩
  · rw [vm, parser.engine, call.2.2.2.2.2]
    exact (copy.fixed built back choice run parser).transaction.1
  · have ptr : readLE r.mem (r.regs 10 + 40) 8 = readLE r.mem (r.regs 10 + 16) 8 := by
      simpa only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] using
        der.1.trans raw.1.symm
    exact LegacyVerifier.readPrefix ptr (der.2.1.trans parser.sigBytes.lastOffset.1) sigBound
      full.2.2.1
  · have len := keyHashLength size
    apply TxRead.readSlice rfl _ (len.le.trans_lt (by decide)) (route.program copy built back
      choice run parser size ok)
    rw [len]
    exact code.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
