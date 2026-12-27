import BtcLean.Impl.ISA.TaprootSpent

/-!
  # Which hashes an input needs

  btcd's newTxSigHashes sorts the inputs of a transaction by the spent script
  and by the outpoint. It reads both in memory. This module gives the same tests
  for the decoded transaction.

  Checked claims:
  * The test of the spent script in memory finds the Taproot programs.
  * An outpoint that is null in memory is null in the decoded transaction.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The outpoint at `at_` is null: 32 zero bytes and the index 0xffffffff. -/
def NullAt (m : Memory) (at_ : Word) : Prop :=
  (∀ i, i < 32 → m (at_ + word i) = 0) ∧ readLE m (at_ + 32) 4 = 0xffffffff

/-- The script of the output at `at_` is a Taproot program. -/
def TapAt (m : Memory) (at_ : Word) : Prop :=
  readLE m (at_ + 16) 8 = 34 ∧ readLE m (readLE m (at_ + 8) 8) 1 = 0x51 ∧
    readLE m (readLE m (at_ + 8) 8 + 1) 1 = 0x20

/-- The bytes of a Taproot program: OP_1 and a push of 32 bytes. -/
def TapScript (code : List UInt8) : Prop :=
  ∃ program : List UInt8, program.length = 32 ∧ code = 0x51 :: 0x20 :: program

/-- The outpoint of a coinbase input. -/
def NullPoint (point : OutPoint) : Prop :=
  point.txid.val = List.replicate 32 0 ∧ point.vout = 0xffffffff

variable {m : Memory} {at_ : Word}

/-- A register with one byte determines the byte. -/
theorem lowOf {b c : BitVec 8} (h : b.zeroExtend 64 = c.zeroExtend 64) : b = c := by bv_decide

/-- The test in memory finds the Taproot programs. -/
theorem tapAt_iff : TapAt m at_ ↔ TapScript (TxRead.output m at_).scriptPubKey.code.val := by
  have code : (TxRead.output m at_).scriptPubKey.code.val =
      ShaReply.argument m (readLE m (at_ + 8) 8) (readLE m (at_ + 16) 8) := by
    change ShaReply.argument m (readLE m (at_ + 8) 8) (readLE m (at_ + 8 + 8) 8) = _
    rw [BitVec.add_assoc]
    rfl
  have size : (TxRead.output m at_).scriptPubKey.code.val.length =
      (readLE m (at_ + 16) 8).toNat := by
    rw [code, ShaReply.argument, List.length_ofFn]
  have byte (i : Nat) (lt : i < (readLE m (at_ + 16) 8).toNat) :
      (TxRead.output m at_).scriptPubKey.code.val[i]'(size ▸ lt) =
        UInt8.ofBitVec (m (readLE m (at_ + 8) 8 + word i)) := by
    simp only [code, ShaReply.argument, List.getElem_ofFn]
  have b0 (lt : 0 < (readLE m (at_ + 16) 8).toNat) :
      (TxRead.output m at_).scriptPubKey.code.val[0]'(size ▸ lt) =
        UInt8.ofBitVec (m (readLE m (at_ + 8) 8)) := by
    have at0 := byte 0 lt
    rwa [show readLE m (at_ + 8) 8 + word 0 = _ from BitVec.add_zero _] at at0
  have b1 (lt : 1 < (readLE m (at_ + 16) 8).toNat) :
      (TxRead.output m at_).scriptPubKey.code.val[1]'(size ▸ lt) =
        UInt8.ofBitVec (m (readLE m (at_ + 8) 8 + 1)) := byte 1 lt
  unfold TapAt
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte]
  generalize (TxRead.output m at_).scriptPubKey.code.val = bytes at size b0 b1
  generalize m (readLE m (at_ + 8) 8) = first at b0
  generalize m (readLE m (at_ + 8) 8 + 1) = second at b1
  generalize readLE m (at_ + 16) 8 = count at size b0 b1
  constructor
  · rintro ⟨rfl, op, push⟩
    have b0 := (b0 (by decide)).trans (congrArg UInt8.ofBitVec (lowOf (c := 0x51) op))
    have b1 := (b1 (by decide)).trans (congrArg UInt8.ofBitVec (lowOf (c := 0x20) push))
    have long : bytes.length = 34 := size
    obtain ⟨a, b, program, rfl⟩ : ∃ a b program, bytes = a :: b :: program := by
      match bytes, long with
      | a :: b :: program, _ => exact ⟨a, b, program, rfl⟩
    refine ⟨program, by simpa using long, ?_⟩
    rw [show a = 0x51 from b0, show b = 0x20 from b1]
  rintro ⟨program, long, rfl⟩
  have number : count.toNat = 34 := by
    rw [← size]
    simp [long]
  have b0 := b0 (by omega)
  have b1 := b1 (by omega)
  refine ⟨BitVec.eq_of_toNat_eq number, ?_, ?_⟩
  · rw [show first = 0x51 from (congrArg UInt8.toBitVec b0).symm]
    rfl
  rw [show second = 0x20 from (congrArg UInt8.toBitVec b1).symm]
  rfl

/-- An outpoint that is null in memory is null in the decoded input. -/
theorem nullAt_input (h : NullAt m at_) : NullPoint (TxRead.input m at_).prevout := by
  constructor
  · change ShaReply.argument m at_ 32 = _
    refine List.ext_getElem (by simp [ShaReply.argument]) fun i lt _ => ?_
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_replicate]
    rw [show m (at_ + BitVec.ofNat 64 i) = 0 from h.1 i (by simpa [ShaReply.argument] using lt)]
    rfl
  change UInt32.ofBitVec ((readLE m (at_ + 32) 4).truncate 32) = _
  rw [h.2]
  rfl

end BtcLean.Impl.ISA.SigHashes
