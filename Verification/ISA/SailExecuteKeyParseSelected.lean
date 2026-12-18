import SailExecuteKeyParseEncoding

/-!
  # The selected transaction at the encoding helper

  The value parser has saved the selected method on the same
  stack that holds its caller and receiver.

  Checked claims:
  * The encoding call keeps both original slices and the
    selected input in addition to passing the signature prefix.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength)
open EngineWitness (separate)
open EngineWitness.KeyHash (verifierMemory verifierFits transactionKept ParserEntry EncodingEntry
  encodingKept)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t : State}

/-- The same shortened signature and zero-extended signing method
reach the checked encoding helper with the selected engine. -/
theorem enterEncoding
    (entry : ParserEntry (verifierMemory tx.body i input input.scriptSig.code.val h)
      tx.body i input.scriptSig.code.val h signature key a s t)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ u method, ValueSteps t u ∧
      EncodingEntry (verifierMemory tx.body i input input.scriptSig.code.val h)
        tx.body i input.scriptSig.code.val h signature key a s t u method := by
  obtain ⟨method, u, last, call, sail⟩ := encodingCall entry
  have kept := encodingKept call
  have hold := transactionKept (entry.kept.trans kept)
  have tx := Spend.TxFixture.bodyAt bounds selected rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.fixed.after (fun _ _ read => call.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  have sb := entry.sigBytes.kept call
  refine ⟨u, method, sail, entry, last, call, call.methodWord, entry.keyBytes.kept call, sb,
    sb.checkedPrefix call, ⟨call.engine.trans entry.engine, ?_⟩, ?_, fixed,
    (entry.code 3 rfl).after kept⟩
  · rw [call.engine]
    exact (call.frame _ _ (by
      rw [entry.engine]
      exact separate (by decide) (by decide) (by decide))).trans entry.flags
  rw [call.engine, entry.engine]
  exact fixed.moved tx hold

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.enterEncoding

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
