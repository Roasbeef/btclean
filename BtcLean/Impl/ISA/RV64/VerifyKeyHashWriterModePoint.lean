import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeIndexCall

/-!
  # Both outpoint paths in the RV64 legacy input loop

  Each path selects exactly one original input and streams the txid
  and output number in order. The follow-up script branch depends on
  whether the effective input count was shortened.

  Checked claims:
  * Both actual SHA continuations admit a joint execution.
  * Every reply pair gives the original outpoint and independent prefix.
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

variable {tx : Tx} {coin : Coin} {input : TxIn} {P Q : State → Prop}

/-- The measured txid call followed by the output-number call
on the same input and the same branch. -/
def PairThrough (bytes : List UInt8) (x : TxIn) (method : UInt8) (s : State)
    (next : State → Prop) : Prop :=
  WriteThrough bytes x.prevout.txid.bytes (idReturn method) s fun mid =>
    WriteThrough (bytes ++ x.prevout.txid.bytes) (Codec.encode x.prevout.vout)
      (pointReturn method) mid next

/-- Both original calls and all replies remain on an extended path. -/
theorem PairThrough.extend (h : PairThrough bytes input method s P)
    (step : ∀ {out}, P out → Q out) : PairThrough bytes input method s Q :=
  WriteThrough.extend h fun pair => pair.extend step

/-- The two reached requests have a joint reply and successor. -/
theorem PairThrough.witness (h : PairThrough bytes input method s P) : ∃ t, P t := by
  obtain ⟨_, _, _, _, _, second⟩ := WriteThrough.witness h
  obtain ⟨_, t, _, _, _, done⟩ := second.witness
  exact ⟨t, done⟩

/-- Both linked writes submit the original outpoint in order.
Their continuation is the selected script or the index test. -/
theorem Cursor.writePoint (size : script.length ≤ 10000)
    (h : Cursor entry tx.body i j method (records tx.body i j method signed) s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (limits : Spend.TxLimits tx.body)
    (small : signed.code.val.length ≤ 10000) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < inputCount tx.body method.toUInt32)
    (pc : s.pc = coreRV64SignatureHashBase + 312) (indirect : Offset method i s.mem) :
    let valid := (List.getElem?_eq_some_iff.mp selected).choose
    let pos := Core.Legacy.inputSource_valid valid active
    let first := records tx.body i j method signed
    let x := tx.body.inputs.val[inputSource i j method.toUInt32]'pos
    PairThrough first x method s fun out => out.pc = pointReturn method ∧
      (anyoneCanPay method.toUInt32 → readLE out.mem hashFrame 8 = word (104 * i)) ∧
      Cursor entry tx.body i j method (pointBytes first x) out := by
  intro valid pos first x
  have fits : first.length ≤ 2 ^ 29 := Spend.LegacySigning.input_bound limits small j
  apply (h.writeId image size limits selected pos pc indirect
    (by unfold first at fits; omega)).extend
  rintro mid ⟨back, addr, off, cursor⟩
  exact cursor.writeIndex image size limits selected pos back addr off (by
    rw [List.length_append,
      tx.body.inputs.val[inputSource i j method.toUInt32].prevout.txid.property]
    unfold first at fits
    omega)

/-- The same prefix through the outpoint is the corresponding
prefix of the independently signed message. -/
theorem point_prefix {hash signature : List UInt8} (size : hash.length = 20)
    (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < inputCount body method.toUInt32) :
    let x := body.inputs.val[inputSource i j method.toUInt32]'(Core.Legacy.inputSource_valid
      valid active)
    let first := records body i j method
      (Spend.LegacyInputs.keyHashScript hash signature size)
    Cursor entry body i j method (pointBytes first x) s →
      Core.Sha.Buffered s.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
          method.toUInt32).take (first.length + 36)) := by
  intro x first h
  rw [← pointBytes_length first x]
  exact (Core.Legacy.sourceOutpoint_take (sig := signature) valid regular size active).symm ▸
    h.stream

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
