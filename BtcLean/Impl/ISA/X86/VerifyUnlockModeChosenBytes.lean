import BtcLean.Impl.ISA.X86.VerifyUnlockModeRecord

/-!
  # The selected source in the effective signing vector

  The preserved source index is independent of the effective row number.
  The full sequence follows the script even under NONE or SINGLE.

  Checked claims:
  * The selected record has its original sequence and a nonempty counted script.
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

/-- The effective input stream through the chosen row consists of
the prior prefix, that row's outpoint, the counted script and its sequence. -/
theorem modeBytes_chosen (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < inputCount body method.toUInt32)
    (same : j = selectedInput i method.toUInt32) :
    let x := body.inputs.val[i]
    let prior := pointChunk (modeBytes method body i hash signature size j) x
    modeBytes method body i hash signature size (j + 1) =
      scriptChunk prior (Spend.keyHashCode hash signature) ++ Codec.encode x.sequence := by
  intro x prior
  unfold modeBytes
  rw [Core.Legacy.record_step valid _ active]
  simp only [(inputSource_selected active).mpr same]
  simp only [Core.Legacy.inputSequence, beq_iff_eq.mpr same,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The outpoint adds precisely 36 bytes. -/
theorem pointChunk_size (bytes : List UInt8) (x : TxIn) :
    (pointChunk bytes x).length = bytes.length + 36 := by
  rw [pointChunk, List.length_append, List.length_append, x.prevout.txid.property]
  rfl

/-- The P2PKH script length and payload fit after an outpoint
with the same bound on the prior effective stream. -/
theorem chosenRoom (size : hash.length = 20) (limit : bytes.length ≤ 2 ^ 22 + 36)
    (sig : List UInt8) :
    (scriptChunk bytes (Spend.keyHashCode hash sig)).length + 4 < 2 ^ 64 := by
  rw [scriptChunk, List.length_append, List.length_append, Spend.keyHashCode_length size]
  split
  · rw [show (CompactSize.encode (UInt64.ofNat 4)).length = 1 from rfl]
    omega
  · rw [show (CompactSize.encode (UInt64.ofNat 25)).length = 1 from rfl]
    omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
