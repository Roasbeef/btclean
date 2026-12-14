import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyPath

/-!
  # The selected RV64 ECDSA public-key parser input

  Checked claims:
  * Both encoding helpers return nil on the original engine's clear flags.
  * The selected key, signature, hash type and receiver survive both calls.
  * The reached instruction starts ECDSAPubKeyParses. This result makes
    no assumption about the parser's answer.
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

/-- Each original slice retains its backing region and exact bytes
through the two encoding checks. -/
theorem ParserSlice.afterPolicy {ptr len : Word} {bytes : List UInt8}
    (arg : ParserSlice m u.mem ptr len bytes)
    (frame : PolicyFrame u.mem out.mem) :
    ParserSlice m out.mem ptr len bytes :=
  ⟨arg.1, arg.2.1, fun _ hj =>
    (frame.kept.byte arg.2.1.backing arg.2.1.outside hj).trans (arg.2.2.1 _ hj), arg.2.2.2⟩

/-- At the public-key parser call, both original unlocking slices
and the selected stripped transaction belong to the same execution. -/
structure KeyParserEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (a s t u out : State) (method : UInt8) : Prop where
  /-- This signature and key came from the selected transaction. -/
  encoding : EncodingEntry m body i sig h signature key a s t u method
  /-- Both encoding checks returned nil and the caller reloaded the original key. -/
  path : EncodingPath t u out method
  /-- The key bytes are readable at the public-key parser's argument. -/
  keyBytes : ParserSlice m out.mem (out.regs 10) (out.regs 11) key.data
  /-- The full signature remains available to the caller. -/
  sigBytes : ParserSlice m out.mem (t.regs 13) (t.regs 14) signature.data
  /-- The selected transaction still occupies the original receiver. -/
  transaction : TxFixture.BodyAt out.mem (t.regs 16 + 8) i body
  /-- The engine and both script headers retain their original fields. -/
  fixed : FromConstructor m i sig h out.mem
  /-- The actual public-key parser is mapped and executable. -/
  loaded : Loaded live old out.mem btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (TextAccess permissions btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses.size)

/-- For a matching key hash, the checked calls reach ECDSAPubKeyParses
with the selected input's actual key, independently of its validity. -/
theorem verifierKey (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method := by
  apply CheckSigThroughIn.continueWith (verifierEncoding bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, method, entry⟩
  obtain ⟨out, path⟩ := entry.parseKey
  have hold := transactionKept (entry.parser.kept.trans path.held.kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.fixed.after (fun _ _ read => path.frame.1 _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  refine ⟨s, t, u, out, method, entry, path, ?_, entry.sigBytes.afterPolicy path.frame,
    ?_, fixed, (entry.parser.code 1 rfl).after path.held.kept⟩
  · rw [path.args.1, path.args.2.1]
    exact entry.keyBytes.afterPolicy path.frame
  rw [entry.parser.engine]
  exact fixed.moved tx hold

/-- For an input in a block within the weight limit the same calls reach
the key parser with no separate restrictions on the transaction's storage. -/
theorem verifierKey_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method :=
  verifierKey (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
