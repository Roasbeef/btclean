import SailExecuteKeyReplyBranch

/-!
  # The key failure exit and the signature parse response

  The key service answers on the original point bytes. The
  successful arm supplies only the preceding signature bytes
  to the second service. Its scratch choice is independent.

  Checked claims:
  * Every key scratch reaches a branch that supports all
    signature scratches without a second request on key failure.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (ParseRequest ParseAnswer ParseExit)
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out : State} {method : UInt8}

/-- Only a successful key parse requests signature parsing. The
response on that arm uses a separately chosen scratch memory. -/
def SignatureReply (t v w : State) (method : UInt8) (signature key : Script.Token)
    (scratch : Memory) (y : State) : Prop :=
  ParseExit t method signature key y ∧
    if keyParses key.data then ParseAnswer scratch w y (signatureParses signature.data.dropLast)
    else y = w ∧ y.mem = v.mem

/-- Each scratch assignment gives the caller one concrete key
response and branch, followed by all signature scratch choices. -/
def ParserReplies (t out : State) (method : UInt8) (signature key : Script.Token)
    (next : State → Prop) : Prop :=
  ParseRequest out btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data ∧
  ∀ keyScratch, ∃ v w, KeyBranch t out method signature key keyScratch v w ∧
    ∀ sigScratch, ∃ y, SignatureReply t v w method signature key sigScratch y ∧ next y

/-- A matched input reaches the key failure block or a response
on the actual saved signature prefix, under every scratch choice. -/
theorem ParsePath.replies (path : ParsePath tx i input h signature key a s t u out method) :
    ParserReplies t out method signature key (fun _ => True) := by
  refine ⟨path.entry.request, fun keyScratch => ?_⟩
  obtain ⟨v, w, branch⟩ := path.branch keyScratch
  refine ⟨v, w, branch, fun sigScratch => ?_⟩
  obtain ⟨_, _, _, _, held, frame, next⟩ := branch
  split at next <;> rename_i ok
  · obtain ⟨_, _, _, request⟩ := next
    obtain ⟨y, answer, start⟩ := held.parseSignature frame ok request
      path.entry.sigBytes.2.2.2.2 sigScratch
    exact ⟨y, ⟨start, by rw [ite_eq_left ok]; exact answer⟩, trivial⟩
  have start : ParseExit t method signature key w :=
    ⟨held, frame, by rw [ite_eq_right ok]; exact next.1⟩
  exact ⟨w, ⟨start, by rw [ite_eq_right ok]; exact ⟨rfl, next.2⟩⟩, trivial⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParsePath.replies

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
