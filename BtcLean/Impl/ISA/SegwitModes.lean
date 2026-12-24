import BtcLean.Impl.ISA.SegwitArgs
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.WitnessScriptCode
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The decisions of the btcd BIP143 serializer

  The serializer tests bits of the hash type, compares the index with the
  number of outputs and looks at the form of the script code. This module
  relates these tests to the reference definitions. Nothing here depends on
  the architecture.

  Checked claims:
  * Each test on the hash type is the test of the reference sighash.
  * The test of the script code recognizes the P2WPKH form.
-/

namespace BtcLean.Impl.ISA.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script BtcLean.Script.Sighash BtcLean.Serialize

variable {start m : Memory} {v : Args} {raw : List UInt8}

/-- The hash type as the frame holds it. -/
def typeWord (v : Args) : Word := v.hashType.toBitVec.zeroExtend 64

/-- The output mode of the hash type. -/
def mode (v : Args) : Word := typeWord v &&& 31

/-- The record of the signed input. -/
def row (start : Memory) (v : Args) (i : Nat) : Word := TxRead.entry start (v.tx + 8) i

/-- The three cached hashes belong to this transaction. -/
def Hashed (start : Memory) (v : Args) : Prop :=
  let body := TxRead.body start v.tx
  ShaReply.argument start v.hashes 32 =
      Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ∧
    ShaReply.argument start (v.hashes + 32) 32 =
      Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ∧
    ShaReply.argument start (v.hashes + 64) 32 = Sha256.sha256d (encodeElems body.outputs.val)

/-- The bit ANYONECANPAY of the hash type. -/
theorem anyone (v : Args) : typeWord v &&& 128 = 0 ↔ ¬anyoneCanPay v.hashType := by
  simp only [typeWord, anyoneCanPay, bne_iff_ne, ne_eq, not_not, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x80 : UInt32).toBitVec = 0x80#32 from rfl,
    show (0 : UInt32).toBitVec = 0#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor <;> intro h <;> bv_decide

/-- The base type is neither SINGLE nor NONE. -/
theorem plainType (v : Args) : typeWord v &&& 31 ||| 1 ≠ 3 ↔
    ¬isSingle v.hashType ∧ ¬isNone v.hashType := by
  simp only [typeWord, isSingle, isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl, show (2 : UInt32).toBitVec = 2#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor
  · intro h
    constructor <;> intro k <;> apply h <;> bv_decide
  rintro ⟨h, k⟩ all
  bv_decide

/-- The output mode with its lowest bit set recognizes SINGLE and NONE. -/
theorem odd (v : Args) : mode v ||| 1 = 3 ↔ isSingle v.hashType ∨ isNone v.hashType := by
  simp only [mode, typeWord, isSingle, isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl, show (2 : UInt32).toBitVec = 2#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor
  · intro h
    by_contra no
    rw [not_or] at no
    obtain ⟨h1, h2⟩ := no
    bv_decide
  rintro (h | h) <;> bv_decide

/-- The output mode 3 is SINGLE. -/
theorem three (v : Args) : mode v = 3 ↔ isSingle v.hashType := by
  simp only [mode, typeWord, isSingle, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor <;> intro h <;> bv_decide

/-- The signed comparison decides whether the output exists. -/
theorem signed {n k : Nat} (hn : n ≤ 2 ^ 61) (hk : k ≤ 2 ^ 61) {c : Word}
    (size : c.toNat = k) : (word n).toInt < c.toInt ↔ n < k := by
  have wn : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The output that the hash type SINGLE selects. -/
def chosen (start : Memory) (v : Args) (i : Nat) : List UInt8 :=
  Codec.encode (TxRead.output start (TxRead.entry start (v.tx + 32) i))

/-- The encoding of an output with a short script is short. -/
theorem output_small {q : Word} (short : TxRead.count m (q + 8) < 2 ^ 60) :
    (Codec.encode (TxRead.output m q)).length < 2 ^ 61 := by
  obtain ⟨out, same⟩ : ∃ out, out = TxRead.output m q := ⟨_, rfl⟩
  have size : out.scriptPubKey.code.val.length = TxRead.count m (q + 8) := by
    rw [same]
    exact List.length_ofFn
  have eight : (Codec.encode out.value).length = 8 := rfl
  have nine := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
  rw [← same]
  change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
  rw [← Script.Sighash.serializeScriptCode_eq_encode, Script.Sighash.serializeScriptCode,
    List.length_append, List.length_append, eight]
  omega

/-- The script code has the P2WPKH form: OP_0 and a push of 20 bytes. -/
def KeyHash (m : Memory) (script size : Word) : Prop :=
  size = 22 ∧ readLE m script 1 = 0 ∧ readLE m (script + 1) 1 = 20

/-- A byte of the script code in memory. -/
theorem rawByte (bytes : ShaReply.argument start v.script (word raw.length) = raw)
    (small : raw.length < 2 ^ 59) {j : Nat} (hj : j < raw.length) :
    raw[j]? = some (UInt8.ofBitVec (start (v.script + word j))) := by
  have fits : (word raw.length).toNat = raw.length := Nat.mod_eq_of_lt (by omega)
  conv_lhs => rw [← bytes]
  simp only [ShaReply.argument, List.getElem?_ofFn, fits, hj, ↓reduceDIte]
  rfl

/-- The test of the program form agrees with the bytes of the script code. -/
theorem form (bytes : ShaReply.argument start v.script (word raw.length) = raw)
    (size : v.size = word raw.length) (small : raw.length < 2 ^ 59) :
    KeyHash start v.script v.size ↔ WitnessScriptCode.KeyHash raw := by
  have load (q : Word) (k : UInt8) :
      readLE start q 1 = k.toBitVec.zeroExtend 64 ↔ UInt8.ofBitVec (start q) = k := by
    have one : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [one]
    constructor
    · intro h
      have low := congrArg (BitVec.truncate 8) h
      simp only [BitVec.truncate, BitVec.zeroExtend] at low
      have eq : start q = k.toBitVec := by bv_decide
      rw [eq]
    rintro rfl
    rfl
  have len : v.size = 22 ↔ raw.length = 22 := by
    rw [size]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    intro h
    rw [h]
    rfl
  rw [KeyHash, WitnessScriptCode.KeyHash, len]
  refine and_congr_right fun len => ?_
  rw [rawByte bytes small (by omega), rawByte bytes small (by omega), Option.some_inj,
    Option.some_inj, ← load, ← load, show v.script + word 0 = v.script from BitVec.add_zero _]
  exact Iff.rfl

end BtcLean.Impl.ISA.Segwit
