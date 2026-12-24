import BtcLean.Impl.ISA.RV64.VerifyBackupMethodChecked
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMalformed
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # All parser histories for the RV64 signature method

  Checked claims:
  * Failed public-key parsing and malformed DER both return a false item.
  * Parsed signatures use the fields of the input, including scalar reset.
  * Every admitted result passes through the original helper return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (ParseRejection RejectsParse keyCopyLength)

/-- The actual parser either refuses an operand or calls verification
on the fields read by the lax parser. Every admitted reply gives the
same Boolean at the interpreter. -/
def MethodReplies (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (s first v x : State) (empty ok : Bool) : Prop :=
  (ok = false ∧ RejectsParse encode signature key x ∧
    ∀ entry p y, ParseRejection encode signature key x entry p y →
      ∃ final, MethodResult flags hash signature key ptr address array s first v y empty ok final) ∨
  (Spend.keyParses key = true ∧ ∃ left right pad skip,
    LaxFields signature.dropLast left right pad skip ∧
    MethodChecked encode compact flags hash signature key left right pad skip
      ptr address array s first v x empty ok)

/-- An actual parser history includes its key reply and, when reached,
the compact parser and verification replies for these same operands. -/
def ReplyHistory (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (signature key : List UInt8) (x y : State) (ok : Bool) : Prop :=
  (ok = false ∧ ∃ entry p, ParseRejection encode signature key x entry p y) ∨
  (Spend.keyParses key = true ∧ ∃ left right pad skip entry p n,
    LaxFields signature.dropLast left right pad skip ∧
    Returned encode compact signature key left right pad skip x entry p n y ok)

/-- The service contracts supply at least one concrete reply history
and the matching interpreter result. -/
theorem MethodReplies.witness
    (path : MethodReplies encode compact flags hash signature.data key.data
      ptr address array s first v x empty ok) (shape : Spend.HasKeyShape key.data) :
    ∃ y final, ReplyHistory encode compact signature.data key.data x y ok ∧
      MethodResult flags hash signature.data key.data ptr address array s first v y empty ok
        final := by
  rcases path with ⟨no, rejects, after⟩ | ⟨good, ls, rs, p, q, pair, checked⟩
  · obtain ⟨entry, p, y, run⟩ := rejects.witness (by have := keyCopyLength shape; omega)
    obtain ⟨final, endAt⟩ := after entry p y run
    exact ⟨y, final, .inl ⟨no, entry, p, run⟩, endAt⟩
  obtain ⟨entry, t, n, y, final, run, endAt⟩ := checked.witness
  exact ⟨y, final, .inr ⟨good, ls, rs, p, q, entry, t, n, pair, run⟩, endAt⟩

/-- Once the checker resumes with the actual digest, parser or verifier
replies determine the clear-flag signature result in the active frame. -/
theorem HashEntry.methodReplies (rep : Faithful encode compact)
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (enc : AtEncoding hash signature.data key.data ptr address array z first site
      (lockingFrame flags s w))
    (request : MethodHash flags tx i coin hash signature.data key.data ptr address array
      first site v method q)
    (writes : KeyHash.LegacyWriter.ResultWrites q.mem x.mem)
    (start : CheckerResumed hash signature.data key.data ptr address array
      first.regs v.regs digest x)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key.data)
    (agrees : KeyHash.returnedTest x = ok)
    (failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses signature.data.dropLast = false → ok = false) :
    MethodReplies encode compact flags hash signature.data key.data
      ptr address array s first v x (tx.inputWitness i).isEmpty ok := by
  by_cases bad : Spend.keyParses key.data = false ∨ Der.parseLax signature.data.dropLast = none
  · have no := failed (bad.imp_right fun h => by simp [Spend.signatureParses, h])
    rw [no]
    refine .inl ⟨rfl, rejectParse start.after encode size shape
      (seq.bounds signature (by simp)).2 bad, ?_⟩
    intro entry p y run
    have back := run.2.2.1
    exact h.methodResult seq pub enc request writes start run.1 size back.pc
      back.restored back.frame _ back.result
  have parsed : Spend.keyParses key.data = true :=
    Bool.eq_true_of_not_eq_false fun no => bad (.inl no)
  cases value : Der.parseLax signature.data.dropLast with
  | none => exact (bad (.inr value)).elim
  | some pair =>
    obtain ⟨r, k⟩ := pair
    obtain ⟨ls, rs, p, q, fields⟩ := Core.SecpParse.laxFields_of_parse value
    have checked := h.methodChecked rep seq pub enc request writes start size shape parsed fields
    rw [agrees] at checked
    exact .inr ⟨parsed, ls, rs, p, q, fields, checked⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
