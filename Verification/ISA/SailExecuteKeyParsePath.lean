import SailExecuteKeyParsePolicy

/-!
  # The paired call to the public-key parser

  The same selected transaction and handler are visible both
  before the constructor and at the key parse request.

  Checked claims:
  * Both helper returns and all intervening segments are paired
    on the original key, signature and selected engine.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength)
open EngineWitness (separate)
open EngineWitness.KeyHash (verifierMemory verifierFits transactionKept KeyParserEntry)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s result : State}

/-- The same signature and key pass through both parser calls,
the final-byte read and the nil encoding returns. -/
structure ParsePath (tx : Tx) (i : Nat) (input : TxIn) (h : List UInt8)
    (signature key : Script.Token) (a s t u out : State) (method : UInt8) : Prop where
  /-- The constructor enters the verifier and value parser. -/
  calls : ParserCalls s t
  /-- The value parser saves the last byte before calling the encoding helper. -/
  encoding : ValueSteps t u
  /-- Both helpers return through the measured nil paths. -/
  policy : PolicySteps t u out
  /-- The ordinary client has this same selected key at parser entry. -/
  entry : KeyParserEntry (verifierMemory tx.body i input input.scriptSig.code.val h)
    tx.body i input.scriptSig.code.val h signature key a s t u out method

/-- The two measured operands reach both encoding checks and carry
the full public key to the linked parser on the same transaction. -/
theorem OperandPath.parseKey (operands : OperandPath tx i input h signature key a s)
    (caller : CheckPath tx i input h signature key result a)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ t u out method, ParsePath tx i input h signature key a s t u out method := by
  obtain ⟨t, calls, parser⟩ := operands.enterParser caller bounds selected unlock size
  obtain ⟨u, method, encoding, entry⟩ := enterEncoding parser bounds selected unlock size
  obtain ⟨out, path, policy⟩ := policySteps entry
  have hold := transactionKept (entry.parser.kept.trans path.held.kept)
  have tx := Spend.TxFixture.bodyAt bounds selected rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.fixed.after (fun _ _ read => path.frame.1 _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  refine ⟨t, u, out, method, calls, encoding, policy, entry, path, ?_,
    entry.sigBytes.afterPolicy path.frame,
    ?_, fixed, (entry.parser.code 1 rfl).after path.held.kept⟩
  · rw [path.args.1, path.args.2.1]
    exact entry.keyBytes.afterPolicy path.frame
  rw [entry.parser.engine]
  exact fixed.moved tx hold

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.OperandPath.parseKey

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
