import BtcLean.Impl.ISA.X86.VerifyUnlockModeAgain

/-!
  # Outpoint reads after both loop entries

  The +640 back edge already has the original vector pointer in RAX.
  Its first checked path can begin directly at the ID write.

  Checked claims:
  * Both entry alternatives issue the same two writes for the active row.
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

/-- Every active input starts its outpoint at the original row.
The direct +640 edge applies only when the full vector is active. -/
theorem ModeCursor.pointAt (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (site : InputStartAt method s)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : j < inputCount body method.toUInt32)
    (first second : Memory) :
    let prefixBytes := modeBytes method body i hash signature size j
    let x := body.inputs.val[inputSource i j method.toUInt32]'
      (inputSource_valid h.source.valid active)
    ∃ mid out, ModePointWrites method i s mid out j prefixBytes x first second ∧
      ModeCursor method body i coin hash signature j
        (prefixBytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout) out := by
  rcases site with pc | ⟨full, pc, start⟩
  · exact h.point size pc saved active first second
  intro prefixBytes x
  have ready : s.pc = coreAMD64SignatureHashBase + idSite method := by
    rw [idSite, ite_eq_right full]
    exact pc
  have lim : prefixBytes.length ≤ 2 ^ 22 := Spend.SerializerInputs.bound h.source.limits size j
  have pos := inputSource_valid h.source.valid active
  obtain ⟨mid, prior, ptr, offset, hashed⟩ := h.writeTxid ready start saved pos lim first
  have fit : (prefixBytes ++ x.prevout.txid.bytes).length ≤ 2 ^ 22 + 32 := by
    rw [List.length_append]
    exact Nat.add_le_add lim x.prevout.txid.property.le
  obtain ⟨out, next, pos, done⟩ := hashed.writeVout prior.pc ptr offset pos fit second
  exact ⟨mid, out, ⟨⟨s, .refl, rfl, ready, prior⟩, next, pos⟩, done⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
