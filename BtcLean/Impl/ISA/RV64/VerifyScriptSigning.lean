import BtcLean.Impl.ISA.RV64.VerifyScriptReplies
import BtcLean.Impl.ISA.RV64.VerifyBackupWriterReturn
import BtcLean.Impl.ISA.Spend.CheckSigRule

/-!
  # CHECKSIG after the encoding checks, for any script code

  This joins the checker's call, the legacy digest, the verification and
  the helper's return. The script code is arbitrary up to two limits: all
  its opcodes parse and none is OP_CODESEPARATOR.

  Checked claims:
  * Every reply to the hash calls leads to the digest of this script code.
  * The caller receives the decision of the independent ECDSA rule.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open Verify (child)
open BtcLean.Secp256k1
open KeyHash.LegacyWriter (MessagePost)
open Core.Legacy (caller)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signed : BtcLean.Script}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {P : State → Prop}

variable [room : StackRoom (BitVec 64)]

/-- Every reply sequence of the signing routine returns this digest. SINGLE
without an output of the same index copies a constant and calls no writer. -/
def DigestReturn (tx : Tx) (i : Nat) (signed : BtcLean.Script) (method : UInt8) (q : State)
    (next : State → Prop) : Prop :=
  if BtcLean.Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ x, SinglePath tx.body i method q x ∧
      HashPost q x (BtcLean.Script.Sighash.legacy signed.code.val tx i method.toUInt32) ∧ next x
  else Flagged.WriterReturn tx i signed method q next

omit room in
/-- At least one reply sequence exists, so the statement is not empty. -/
theorem DigestReturn.witness (h : DigestReturn tx i signed method s P) : ∃ x, P x := by
  unfold DigestReturn at h
  split at h
  · obtain ⟨x, _, _, ok⟩ := h
    exact ⟨x, ok⟩
  obtain ⟨x, _, ok⟩ := Flagged.WriterReturn.witness h
  exact ⟨x, ok⟩

/-- The checker's call returns the legacy digest of its script code. -/
theorem AtDigest.digest
    (h : AtDigest (supplied := caller tx i coin) script signed.code.val signature key buffer ptr
      address array r method s t)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (pos : 0 < signed.code.val.length) (tokens : Spend.SeparatorFree signed.code.val 0)
    (bound : signature.length ≤ 520) (keyBound : key.length ≤ 65)
    (next : ∀ {x}, Digested (supplied := caller tx i coin) script signed.code.val signature key
      buffer ptr address array r
      (BtcLean.Script.Sighash.legacy signed.code.val tx i method.toUInt32) s x → P x) :
    DigestReturn tx i signed method t P := by
  let _ := caller tx i coin
  have call := h.hashCall pos tokens
  unfold DigestReturn
  split
  · obtain ⟨single, missing⟩ := ‹_ ∧ _›
    obtain ⟨x, path, post⟩ := call.single limits selected single missing
    have whole : MessagePost t x
        (BtcLean.Script.Sighash.legacy signed.code.val tx i method.toUInt32) :=
      ⟨post.pc, post.restored, post.result,
        fun a n low high => post.frame a n (low.storeField 336 832 (by decide)) high, post.bytes⟩
    exact ⟨x, path, post, next (h.resume whole bound keyBound)⟩
  exact Flagged.writerReturn call limits selected ‹_› fun post =>
    next (h.resume post bound keyBound)

omit room in
/-- The independent rule for a legacy script is this verification. -/
theorem checkEcdsa_legacy {spent : List TxOut} (last : signature.getLast? = some method) :
    (⟨spent, i, tx⟩ : BtcLean.Script.SpendContext).checkEcdsa signature key code .base =
      Ecdsa.verifyEncoded false key signature.dropLast
        (BtcLean.Script.Sighash.legacy code tx i method.toUInt32).bytes := by
  unfold BtcLean.Script.SpendContext.checkEcdsa
  rw [last]
  rfl

/-- From the checker's entry, either the key's shape is refused, or every
reply of the hash and curve calls gives the caller the decision `ok`. -/
def Decides (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (signed : BtcLean.Script) (signature key : List UInt8) (r : Nat → Word)
    (w : State) (ok : Bool) : Prop :=
  (ok = false ∧ ¬Spend.HasKeyShape key ∧ ∃ y t, Steps w y ∧ Decided false r w y t) ∨
  Spend.HasKeyShape key ∧ ∃ method q, signature.getLast? = some method ∧ Steps w q ∧
    q.pc = coreRV64SignatureHashBase ∧
    DigestReturn tx i signed method q fun x =>
      VerifyReplies encode compact signature key x ok fun y => ∃ t, Decided ok r w y t

/-- The helper returns the reference decision for every nonempty key and
signature, whatever locking script it runs in. -/
theorem AtChecker.decides
    (h : AtChecker (supplied := caller tx i coin) flags 0 script signed.code.val signature key
      buffer ptr address array r s w)
    (rep : Faithful encode compact) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (tokens : Spend.SeparatorFree signed.code.val 0) (codePos : 0 < signed.code.val.length)
    (space : BeforeBuffer ptr address array signature key) (bound : signature.length ≤ 520)
    (keyPos : 0 < key.length) (keyBound : key.length ≤ 520) (top : r 2 = child sp)
    (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs) {spent : List TxOut} :
    Decides encode compact tx i signed signature key r w
      ((⟨spent, i, tx⟩ : BtcLean.Script.SpendContext).checkEcdsa signature key
        signed.code.val .base) := by
  let _ := caller tx i coin
  have fixed' := fixed.trans h.globals
  have pos := h.memory.store.signed
  cases last : signature.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp last] at pos
  | some method =>
    rw [checkEcdsa_legacy last]
    by_cases good : Spend.HasKeyShape key
    · have width : key.length ≤ 65 := by have := keyCopyLength good; omega
      obtain ⟨a, copied⟩ := h.copyKey good
      obtain ⟨b, taken⟩ := copied.copySignature h.args good space bound
      obtain ⟨q, call⟩ := taken.callHash h.args last bound width
      exact .inr ⟨good, method, q, last, call.path, call.pc,
        call.digest limits selected codePos tokens bound width fun ready =>
          ready.replies rep h.args bound good top even fixed'⟩
    obtain ⟨y, steps, answer⟩ := h.reject keyPos keyBound good
    obtain ⟨t, done⟩ := answer.finish top even fixed'
    exact .inl ⟨Spend.verifyEncoded_of_failed_parse (.inl (Spend.keyParses_of_bad_shape good)),
      good, y, t, steps, done⟩

omit room in
/-- The statement is inhabited: some reply sequence returns the decision. -/
theorem Decides.witness (h : Decides encode compact tx i signed signature key r w ok) :
    ∃ y t, Decided ok r w y t := by
  rcases h with ⟨no, _, y, t, _, done⟩ | ⟨good, _, _, _, _, _, run⟩
  · exact ⟨y, t, no ▸ done⟩
  obtain ⟨x, replies⟩ := run.witness
  obtain ⟨y, t, done⟩ := replies.witness (by have := keyCopyLength good; omega)
  exact ⟨y, t, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
