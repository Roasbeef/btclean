import BtcLean.Impl.ISA.X86.EngineWitnessParsePath

/-!
  # The selected legacy x86-64 ECDSA parse responses

  Checked claims:
  * The selected key reaches the first parser and only a successful
    response calls the second parser with the signature prefix.
  * Arbitrary lower scratch at either call leaves the caller's
    frame, saved hash method and selected transaction in place.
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


variable {method : UInt8}

/-- Every key response goes through the checked caller before any
signature response. Both model results use the original selected bytes. -/
theorem KeyParserEntry.branch
    (entry : KeyParserEntry m body i sig h signature key s v out t result method)
    (unlock : PushSequence sig [signature, key]) :
    Parsed out result method signature key (ParseExit out method signature key) := by
  refine ⟨entry.request, fun scratch => ?_⟩
  obtain ⟨u, reply⟩ := parseAnswer entry.path.stack (entry.answer scratch)
  have held := entry.path.held.parse.answer reply
  have code := (entry.encoding.parser.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl).after held.kept
  have pc := reply.pc.trans entry.request.2.2.2.1
  obtain ⟨_, w, run, bp, g, tls, lo, hi, branch⟩ :=
    branchKey u code.1 code.2.1 (readable (by decide)) (writable (by decide) (by decide))
      pc reply.stack _ reply.result
  have more := held.after (u := w) bp g tls lo hi
  refine ⟨u, w, reply, pc, run, ?_⟩
  by_cases ok : keyParses key.data = true
  · rw [ite_eq_left ok] at branch ⊢
    obtain ⟨target, top, ptr, len, cap, mem⟩ := branch
    obtain ⟨_, n, _, _, _, _, _, x, z, _⟩ := held.saved
    have st := more (by rw [mem]; apply Framed.write (by decide); exact fun _ _ _ => rfl)
    have req := st.request entry.encoding.parser unlock target top
      (by rw [mem, Scan.read_eight]) (ptr.trans x) (len.trans n)
    exact ⟨st, ptr.trans x, len.trans n, cap.trans z, req,
      st.parseSignature ok req entry.sigBytes.2.2.2.2⟩
  rw [ite_eq_right ok] at branch ⊢
  obtain ⟨target, top, mem⟩ := branch
  have st := more (by rw [mem]; exact fun _ _ _ => rfl)
  exact ⟨st, target, mem, st, top, by rw [ite_eq_right ok]; exact target⟩

/-- A matching key hash reaches the two modeled parse decisions, with
no signature request on key failure. The caller must still return. -/
theorem verifierParsed (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method ∧
        Parsed out result method signature key (ParseExit out method signature key) := by
  apply CheckSigThroughIn.continueWith (verifierKey bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, t, result, method, entry⟩
  exact ⟨v, out, t, result, method, entry, entry.branch unlock⟩

/-- For a selected block input the parser receives the actual key and,
on success, its paired signature prefix under the two external models. -/
theorem verifierParsed_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method ∧
        Parsed out result method signature key (ParseExit out method signature key) :=
  verifierParsed (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
