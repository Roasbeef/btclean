import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodySlots

/-!
  # The actual RV64 body writer and method

  Checked claims:
  * The writer still targets the pinned digest method.
  * All eight initial words and the unused tail survive up to body entry.
  * The measured body pointer and saved tag read back the independent preimage.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

open BtcLean.Serialize

/-- The dynamic table still identifies the linked Write method in
the memory seen by the body writer. -/
theorem BodyFrame.writerWords (held : BodyFrame g.mem d.mem)
    (enc : EncoderAt tx i h sig method ptr x f g) (call : BodyCall b d) :
    WriterWords d.mem (d.regs 11) := by
  have words := enc.words
  rw [enc.call.writer.1] at words
  rw [call.writer.1]
  unfold WriterWords
  simp (disch := decide) only [held.read]
  exact words

/-- No serializer setup byte has changed the eight initial state
words, pending block, counters or variant flag of the actual receiver. -/
theorem BodyFrame.initial (held : BodyFrame g.mem d.mem)
    (enc : EncoderAt tx i h sig method ptr x f g) (call : BodyCall b d) :
    HashInitial d.mem (d.regs 12) := by
  have init := enc.initial
  rw [enc.call.writer.2] at init
  rw [call.writer.2]
  constructor
  · intro j
    have width : (word (4 * j.val)).toNat = 4 * j.val := Nat.mod_eq_of_lt (by omega)
    have lo : serializerSP.toNat + 200 ≤ hashPtr.toNat := by decide
    have hi : hashPtr.toNat + 120 ≤ buffer.toNat := by decide
    have last := buffer.isLt
    have pos : (hashPtr + word (4 * j.val)).toNat = hashPtr.toNat + (word (4 * j.val)).toNat :=
      BitVec.toNat_add_of_lt (by omega)
    rw [held.read (by omega) (by omega)]
    exact init.1 j
  intro j lo hi
  exact (held.byte (by decide) (by decide) hi).trans (init.2 j lo hi)

/-- Read the actual working body and saved method in the encoder
frame. This describes the independent input to the hash function. -/
def BodyMessage (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (d : State) : Prop :=
  let header := TxRead.body d.mem (d.regs 10)
  let tag := UInt32.ofBitVec ((readLE d.mem (d.regs 2 + 216) 4).truncate 32)
  let bytes := Codec.encode header ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode h sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode h sig) tx i method.toUInt32

/-- The actual first argument and saved four-byte tag agree with
the independent sighash input before any transaction writes. -/
theorem BodyCall.message {size : h.length = 20} (call : BodyCall b d)
    (slots : SerializerSlots method d.mem)
    (data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) d.mem) :
    BodyMessage tx i h sig method d := by
  unfold BodyMessage
  dsimp only
  rw [call.tx, call.caller.1, show serializerSP + 216 = encoderSP + 56 by decide]
  exact ⟨congrArg UInt32.ofBitVec slots.tag,
    TxCopy.body_preimage size data.valid data.regular slots.tag data.readBody,
    TxCopy.body_digest (tx := tx) size data.valid data.regular slots.tag data.readBody⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
