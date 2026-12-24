import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRows

/-!
  # The whole RV64 effective input vector

  A nonempty transaction supplies a valid first row. After the
  final write the checked comparison exits before any further load.

  Checked claims:
  * Every bounded interval executes with the corresponding next cursor.
  * Starting at position zero yields the complete input vector at +690.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {signed : Script} {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

variable {input : TxIn} {tx : Tx} {coin : Coin} {n : Nat}

/-- Every bounded interval of effective inputs reaches its final
position, including the empty interval at the count. -/
theorem Position.walk
    (h : Position entry tx.body i j method (records tx.body i j method signed) s)
    (source : ScriptSource (supplied := caller tx i coin) script
      signed.code.val base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (fit : j + n ≤ inputCount tx.body method.toUInt32) :
    Rows tx.body i method signed j n s
      (Position entry tx.body i (j + n) method
        (records tx.body i (j + n) method signed)) := by
  induction n generalizing j s with
  | zero =>
    rw [Rows]
    exact h
  | succ n ih =>
    rw [Rows]
    apply (h.step source limits selected (by omega)).extend
    intro t next
    rw [show j + (n + 1) = (j + 1) + n by omega]
    exact ih next (by omega)

/-- The retained setup and the complete input loop end at the
output decision with precisely the effective record prefix. -/
theorem writeInputs (h : AtInputs tx.body i method entry s)
    (source : ScriptSource (supplied := caller tx i coin) script
      signed.code.val base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    let n := inputCount tx.body method.toUInt32
    ∃ start, CheckedTrace permissions s start ∧ start.pc = coreRV64SignatureHashBase + 312 ∧
      Rows tx.body i method signed 0 n start fun out =>
        out.pc = coreRV64SignatureHashBase + 690 ∧
        Cursor entry tx.body i n method (records tx.body i n method signed) out := by
  intro n
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨start, path, pc, cursor, off⟩ := firstCursor h source.image source.size valid signed
  have initial : Position entry tx.body i 0 method (records tx.body i 0 method signed)
      start := ⟨by rw [ite_eq_left h.positive]; exact pc, cursor, fun _ _ => off⟩
  refine ⟨start, path, pc, (initial.walk source limits selected (n := n)
    (by rw [Nat.zero_add])).extend ?_⟩
  rintro out ⟨exit, final, _⟩
  rw [Nat.zero_add] at exit final
  rw [ite_eq_right (Nat.lt_irrefl _)] at exit
  exact ⟨exit, final⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
