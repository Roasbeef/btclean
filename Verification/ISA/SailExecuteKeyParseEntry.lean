import SailExecuteKeyParseCalls

/-!
  # The original engine and slices at the byte parser

  Use the same checked handler entry as the paired pop path.
  Its payload views remain available after the two linked calls.

  Checked claims:
  * The parser reads the full signature, key and transaction
    from the original matched input.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength)
open EngineWitness (separate)
open EngineWitness.KeyHash (verifierMemory verifierFits transactionKept ParserEntry)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {a s result : State}

/-- The linked constructor passes both actual nonempty slices to
the byte parser and preserves the selected receiver and caller. -/
theorem OperandPath.enterParser (path : OperandPath tx i input h signature key a s)
    (entry : CheckPath tx i input h signature key result a)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ out, ParserCalls s out ∧
      ParserEntry (verifierMemory tx.body i input input.scriptSig.code.val h)
        tx.body i input.scriptSig.code.val h signature key a s out := by
  obtain ⟨z, _, _, _, _, call⟩ := entry.call
  have receiver := path.receiver size
  have ctx := receiver.context
  obtain ⟨out, route, sail⟩ := parserCalls ctx
  obtain ⟨pk, sb⟩ := route.inputs ctx.call call unlock
  have kept := (ctx.call.kept call).trans route.kept
  have fixed := route.fixed receiver.fixed
  have hold := transactionKept kept
  have tx := Spend.TxFixture.bodyAt bounds selected rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have engine := route.args.2.1
  refine ⟨out, sail, receiver, route, ?_, pk, sb, engine.trans ctx.call.engine,
    route.flags ctx.call call, ?_, ?_, fixed, kept,
    fun j idx => (ctx.code j idx).after route.kept⟩
  · exact (route.frame _ _ (separate (by decide) (by decide) (by decide))).trans ctx.guard
  · rw [engine, ctx.call.engine]
    exact fixed.moved tx hold
  rw [engine]
  exact (route.frame _ _ (by
    rw [ctx.call.engine]
    exact separate (by decide) (by decide) (by decide))).trans receiver.current

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.OperandPath.enterParser

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
