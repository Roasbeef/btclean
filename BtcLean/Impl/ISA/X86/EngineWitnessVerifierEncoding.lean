import BtcLean.Impl.ISA.X86.EngineWitnessEncodingCall

/-!
  # The x86-64 selected CHECKSIG encoding request

  Checked claims:
  * For the matching legacy key-hash spend the original transaction
    and both inputs remain available at checkSignatureEncoding.
  * The handler saves the selected signature's last byte and checks
    exactly the prefix, including an empty one.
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

/-- The actual encoding call, before inspecting the shortened signature. -/
structure EncodingEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (s v out t : State) (method : UInt8) : Prop where
  /-- Both checked parser calls start from the selected transaction. -/
  parser : ParserEntry m body i sig h signature key s v out
  /-- The original last byte selects the eventual hash method. -/
  last : signature.data.getLast? = some method
  /-- The callee receives the original data pointer and reduced length. -/
  call : EncodingCall permissions valueFrame out t
  /-- The checked CALL installed the parser's new return link. -/
  link : readLE t.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The hash method and arguments remain in the caller's slots. -/
  saved : EncodingSaved out t.mem method
  /-- Both nonempty inputs still have their original contents. -/
  keyBytes : ParserSlice t.mem (out.regs 0) (out.regs 3) key.data
  /-- The original signature retains its hash-type byte. -/
  sigBytes : ParserSlice t.mem (out.regs 7) (out.regs 6) signature.data
  /-- The arguments select exactly the prefix before that byte. -/
  prefixBytes : t.regs 1 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      t.mem (t.regs 3 + word j) = signature.data.dropLast[j].toBitVec)
  /-- The check runs on the selected engine, with flags off. -/
  receiver : t.regs 0 = window 0 ∧ readLE t.mem (t.regs 0 + 0) 4 = 0
  /-- The receiver's transaction still denotes the original body. -/
  transaction : TxFixture.BodyAt t.mem (t.regs 0 + 8) i body
  /-- The signature encoding checker remains mapped. -/
  loaded : Loaded live old t.mem btcdAMD64CheckSignatureEncodingBase
    btcdAMD64CheckSignatureEncoding
    (UserSpan permissions.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)

/-- The selected signature's last byte and the possibly empty prefix reach
their actual parser slots and registers on the matching path. -/
theorem verifierEncoding (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t method, EncodingEntry m body i sig h signature key s v out t method := by
  apply CheckSigThroughIn.continueWith (verifierParser bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, entry⟩
  obtain ⟨t, method, last, call, link, saved⟩ := entry.encoding unlock
  obtain ⟨kg, sg⟩ := entry.separated unlock
  have sb := entry.sigBytes.kept sg call
  have kept : Core.Heap.Preserved live old 296 out.mem t.mem :=
    fun _ _ span gap => call.frame _ _ (outside (by decide) (by decide) span gap)
  have hold := transactionKept (entry.kept.trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have fixed := entry.fixed.after (fun _ _ read => call.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  obtain ⟨_, _, _, _, _, _, _, _, engine, _⟩ := id call
  refine ⟨v, out, t, method, entry, last, call, link, saved, entry.keyBytes.kept kg call, sb,
    sb.checkedPrefix call, ⟨engine.trans entry.engine, ?_⟩, ?_, (entry.code 2 rfl).after kept⟩
  · rw [engine, entry.engine]
    exact fixed.legacy.2.1
  rw [engine, entry.engine]
  exact fixed.moved tx hold

/-- Block weight suffices for reaching the linked encoding check with the
chosen signature, key, hash method and legacy transaction. -/
theorem verifierEncoding_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t method, EncodingEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t method :=
  verifierEncoding (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
