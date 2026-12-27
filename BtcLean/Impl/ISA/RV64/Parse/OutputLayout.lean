import BtcLean.Impl.ISA.RV64.Parse.ReadBytes
import BtcLean.Impl.ISA.RV64.Parse.ScriptLayout

/-!
  # Output records that a reader has built on RV64

  Checked claims:
  * `made_output`: an amount and a finished script are a finished output.
  * `output_none`, `output_some`: the decoder of the specification reads an
    output as Core does.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- An output record of 40 bytes. -/
def outputLayout : RowLayout TxOut where
  holds := OutputAt
  step := 40
  live _ := True
  mono := Tighter.output

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a : Word} {x : TxOut}
  {m : Memory} {bs rest xs : List UInt8}

/-- An amount and a finished script are a finished output. -/
theorem made_output (value : readLE m a 8 = x.value.toBitVec)
    (script : Made H scriptLayout far (a + 8#64) x.scriptPubKey.code.val m) :
    Made H outputLayout far a x m := by
  obtain ⟨_, parts, fresh, all⟩ := script
  refine ⟨trivial, parts, fresh, fun b out record moved keep => ?_⟩
  have record : Shown p.readable 8 (b, 40) := record
  have part : Part (b + 8#64, 32) (b, 40) := part_slice (o := 8) (by decide)
  have value' := moved.field 0 8 (by decide) fun _ _ _ => trivial
  simp only [word, BitVec.add_zero] at value'
  have inner : Shown p.readable 8 (b + 8#64, 32) := ⟨by
    have := record.aligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    omega, (shown_slice (o := 8) record (by decide)).read⟩
  refine ⟨shut_given record fun _ => .inr, value'.trans value,
    Tighter.script (shut_tighter ?_) (all _ out inner (fun i lt _ => ?_) keep)⟩
  · rintro y (mem | hit)
    · exact .inl mem
    · exact .inr (part y hit)
  · have byte := moved (8 + i) (by change 8 + i < 40; change i < 32 at lt; omega) trivial
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte

/-- Core finds too few bytes for the amount. -/
theorem output_short (few : bs.length < 8) : Codec.decode (α := TxOut) bs = none := by
  have amount : Codec.decode (α := UInt64) bs = none := by
    change (decodeBitVecLE 8 bs).map _ = none
    rw [decode_short few]
    rfl
  change (decodeProd (α := UInt64) (β := Script) bs).map _ = none
  rw [decodeProd, Option.bind_eq_bind, amount]
  rfl

/-- The amount is a word in memory, and Core reads the script behind it. -/
theorem output_rest (enough : 8 ≤ bs.length) (text : Spells a (bs.take 8) m)
    (small : bs.length ≤ sizeLimit) :
    (readBytes (bs.drop 8) = none → Codec.decode (α := TxOut) bs = none) ∧
    ∀ xs rest, readBytes (bs.drop 8) = some (xs, rest) → ∃ x : TxOut,
      Codec.decode bs = some (x, rest) ∧ readLE m a 8 = x.value.toBitVec ∧
        x.scriptPubKey.code.val = xs := by
  obtain ⟨v, found, value⟩ := decode_word enough text
  have amount : Codec.decode (α := UInt64) bs = some (⟨v⟩, bs.drop 8) := by
    change (decodeBitVecLE 8 bs).map _ = _
    rw [found]
    rfl
  have split : Codec.decode (α := TxOut) bs =
      (Codec.decode (α := CountedList UInt8) (bs.drop 8)).map fun y => (⟨⟨v⟩, ⟨y.1⟩⟩, y.2) := by
    change (decodeProd (α := UInt64) (β := Script) bs).map _ = _
    rw [decodeProd, Option.bind_eq_bind, amount, Option.bind_some]
    change (((Codec.decode (α := CountedList UInt8) (bs.drop 8)).map _).bind _).map _ = _
    cases Codec.decode (α := CountedList UInt8) (bs.drop 8) <;> rfl
  refine ⟨fun none => ?_, fun xs rest some => ?_⟩
  · rw [split, bytes_none (by rw [List.length_drop]; omega) none]
    rfl
  · obtain ⟨y, rfl, found⟩ := bytes_some some
    refine ⟨⟨⟨v⟩, ⟨y⟩⟩, by rw [split, found]; rfl, ?_, rfl⟩
    apply BitVec.eq_of_toNat_eq
    rw [readLE_toNat _ _ (by decide), ← value]

end BtcLean.Impl.ISA.RV64.Parse
