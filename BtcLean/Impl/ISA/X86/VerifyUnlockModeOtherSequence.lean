import BtcLean.Impl.ISA.X86.VerifyUnlockModeSkip
import BtcLean.Impl.ISA.X86.VerifyUnlockModePointAt

/-!
  # The two sequence continuations after a zero length

  The original load returns with an incremented cursor at +947. The zero
  store returns to +830 and advances there before selecting its successor.

  Checked claims:
  * Both calls preserve the original frame and append the measured sequence.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}

/-- The two writers return to different increments. They agree on
the position of the next active input or the terminal state. -/
def OtherSequence (method : UInt8) (body : TxBody) (j : Nat) (bytes : List UInt8)
    (x : TxIn) (scratch : Memory) (s out : State) : Prop :=
  ∃ back,
    (if clearSequence method then
        InputWrite s back j (coreAMD64SignatureHashBase + 830) bytes
          (Codec.encode (0 : UInt32)) scratch
      else InputWrite s back (j + 1) (coreAMD64SignatureHashBase + 947) bytes
        (Codec.encode x.sequence) scratch) ∧
    CheckedTrace permissions back out ∧ InputAt body (j + 1) method out ∧ out.mem = back.mem

/-- The local effect bound covers the reached sequence path. -/
theorem OtherSequence.frame (h : OtherSequence method body j bytes x scratch s out) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, write, _, _, mem⟩ := h
  rw [mem]
  split at write <;> exact write.frame

/-- A nonselected input writes the row's original sequence, except
that NONE and SINGLE write a local four-byte zero. -/
theorem ModeCursor.otherSequence
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + (if clearSequence method then 798 else 903))
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (active : j < body.inputs.val.length) (full : ¬anyoneCanPay method.toUInt32)
    (fits : bytes.length + 4 < 2 ^ 64) (scratch : Memory) :
    let row := body.inputs.val[j]
    let value : UInt32 := if clearSequence method then 0 else row.sequence
    ∃ out, OtherSequence method body j bytes row scratch s out ∧
      ModeCursor method body i coin hash signature (j + 1) (bytes ++ Codec.encode value) out := by
  intro row value
  by_cases clear : clearSequence method
  · rw [ite_eq_left clear] at site
    obtain ⟨back, write, live⟩ := h.zeroSequence site fits scratch
    obtain ⟨out, path, next, mem, result⟩ := live.zeroBack write.pc full active
    exact ⟨out, ⟨back, by rw [ite_eq_left clear]; exact write, path, next, mem⟩,
      by rw [show value = 0 from ite_eq_left clear]; exact result⟩
  rw [ite_eq_right clear] at site
  obtain ⟨back, write, live⟩ := h.writeSequence site offset active fits scratch
  have limit : j + 1 ≤ inputCount body method.toUInt32 := by
    rw [inputCount, ite_eq_right full]
    exact active
  obtain ⟨out, path, dst, mem, result⟩ := live.advance write.pc limit
  exact ⟨out, ⟨back, by rw [ite_eq_right clear]; exact write, path, .ofSite dst, mem⟩,
    by rw [show value = row.sequence from ite_eq_right clear]; exact result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
