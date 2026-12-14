import BtcLean.Impl.ISA.RV64.EngineWitnessParsePath

/-!
  # The selected RV64 parser outcomes

  Checked claims:
  * The key decision reaches the actual branch in the value parser.
  * The signature service runs only after key success and consumes
    the prefix of the same measured signature.
  * Each response may independently change its lower private stack.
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

/-- A failed key parse goes directly to its error handler. Otherwise
the checked caller reloads the original slice with the reduced length. -/
theorem KeyParserEntry.branch
    (entry : KeyParserEntry m body i sig h signature key a s t u out method) :
    Parsed t out method signature key (ParseExit t method signature key) := by
  refine ⟨entry.request, fun scratch => ?_⟩
  obtain ⟨v, reply⟩ := parseAnswer entry.path.held.stack (entry.answer scratch)
  have pc := reply.pc.trans entry.path.link
  have held := entry.path.held.answer reply
  have code := (entry.encoding.parser.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl).after held.kept
  obtain ⟨w, run, top, thread, mem, branch⟩ :=
    branchKey (r := v.regs) code.1 code.2.1 held.stack (keyParses key.data) reply.result
      (readable (by decide)) (by decide)
  rw [← pc] at run
  have st := held.after top thread (by rw [mem]; exact ⟨fun _ _ _ => rfl, rfl⟩)
  have frame : ParseFrame t w := by
    unfold ParseFrame
    rw [mem]
    exact entry.frame.after reply
  refine ⟨v, w, reply, pc, run, st, ?_⟩
  by_cases ok : keyParses key.data = true
  · rw [ite_eq_left ok] at branch ⊢
    obtain ⟨target, link, ptr, len, cap⟩ := branch
    obtain ⟨_, _, _, _, _, x, n, z, _⟩ := held.saved
    have req := st.request entry.encoding.parser target link (ptr.trans x) (len.trans n)
    exact ⟨ptr.trans x, len.trans n, cap.trans z, req,
      st.parseSignature frame ok req entry.sigBytes.2.2.2.2⟩
  rw [ite_eq_right ok] at branch ⊢
  exact ⟨branch, mem, st, frame, by rw [ite_eq_right ok]; exact branch⟩

/-- A selected input with a matching key hash reaches the decision
of each required parse service through the actual value parser. -/
theorem verifierParsed (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (ParseExit t method signature key) := by
  apply CheckSigThroughIn.continueWith (verifierKey bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry⟩
  exact ⟨s, t, u, out, method, entry, entry.branch⟩

/-- A selected block input needs only the block weight bound to realize
the same measured parser arguments and both service outcomes. -/
theorem verifierParsed_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method ∧
        Parsed t out method signature key (ParseExit t method signature key) :=
  verifierParsed (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
