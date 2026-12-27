import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Parse.ReadBytes
import BtcLean.Impl.ISA.RV64.Parse.ScriptLayout
import BtcLean.Impl.ISA.RV64.Parse.WordRead

/-!
  # Transaction inputs that are read

  Checked claims:
  * `made_input`: a hash, two numbers, a finished script and three zero words
    are a finished input without a witness stack.
  * `header_zero`, `zero_header`: three zero words are 24 zero bytes.
  * `input_none`, `input_some`: the parts of an input in the stream decide the
    result of the decoder.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- An input record of 104 bytes. Four bytes behind the number of the output and
four bytes behind the sequence number are padding. The header of the witness
stack behind them is zero. -/
def inputLayout : RowLayout TxIn where
  holds := InputAt
  step := 104
  live i := i < 36 ∨ 40 ≤ i ∧ i < 76 ∨ 80 ≤ i
  core i := i < 36 ∨ 40 ≤ i ∧ i < 76
  within := fun own => own.imp_right .inl
  extra f := ∀ i < 24, f (80 + i) = 0#8
  moves := fun same zero i lt => (same _ (by omega) (.inr (.inr (by omega)))).trans (zero i lt)
  mono := Tighter.input

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a : Word} {x : TxIn}
  {m : Memory} {bs rest xs : List UInt8}

/-- Three zero words are 24 zero bytes. -/
theorem header_zero (first : readLE m (a + 80#64) 8 = 0#64) (last : readLE m (a + 88#64) 8 = 0#64)
    (stop : readLE m (a + 96#64) 8 = 0#64) (i : Nat) (lt : i < 24) :
    m (a + word (80 + i)) = 0#8 := by
  have byte (o j : Nat) (zero : readLE m (a + BitVec.ofNat 64 o) 8 = 0#64) (small : j < 8) :
      m (a + word (o + j)) = 0#8 := by
    have := readLE_byte m (a + BitVec.ofNat 64 o) (w := 8) (le_refl _) small
    rw [zero] at this
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact this.symm.trans (by simp)
  by_cases one : i < 8
  · exact byte 80 i first one
  by_cases two : i < 16
  · rw [show 80 + i = 88 + (i - 8) by omega]
    exact byte 88 (i - 8) last (by omega)
  · rw [show 80 + i = 96 + (i - 16) by omega]
    exact byte 96 (i - 16) stop (by omega)

/-- And 24 zero bytes are three zero words. -/
theorem zero_header (all : ∀ i < 24, m (a + word (80 + i)) = 0#8) :
    readLE m (a + 80#64) 8 = 0#64 ∧ readLE m (a + 88#64) 8 = 0#64 ∧
      readLE m (a + 96#64) 8 = 0#64 := by
  have read (o : Nat) (low : o + 8 ≤ 24) : readLE m (a + BitVec.ofNat 64 (80 + o)) 8 = 0#64 := by
    have bytes (j : Nat) (lt : j < 8) :
      m (a + BitVec.ofNat 64 (80 + o) + BitVec.ofNat 64 j) = 0#8 := by
      have := all (o + j) (by omega)
      rwa [word, ← Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have := bytes 0 (by decide)
    have := bytes 1 (by decide)
    have := bytes 2 (by decide)
    have := bytes 3 (by decide)
    have := bytes 4 (by decide)
    have := bytes 5 (by decide)
    have := bytes 6 (by decide)
    have := bytes 7 (by decide)
    simp_all [readLE]
  exact ⟨read 0 (by decide), read 8 (by decide), read 16 (by decide)⟩

/-- The parts of a finished input. -/
theorem made_input (txid : Spells a x.prevout.txid.bytes m)
    (vout : readLE m (a + 32#64) 4 = x.prevout.vout.toBitVec.setWidth 64)
    (script : Made H scriptLayout far (a + 40#64) x.scriptSig.code.val m)
    (sequence : readLE m (a + 72#64) 4 = x.sequence.toBitVec.setWidth 64)
    (first : readLE m (a + 80#64) 8 = 0#64) (last : readLE m (a + 88#64) 8 = 0#64)
    (stop : readLE m (a + 96#64) 8 = 0#64) : Made H inputLayout far a x m := by
  obtain ⟨_, parts, fresh, all⟩ := script
  refine ⟨header_zero first last stop, parts, fresh, fun b out record moved keep => ?_⟩
  have record : Shown p.readable 8 (b, 104) := record
  have part : Part (b + 40#64, 32) (b, 104) := part_slice (o := 40) (by decide)
  have field (o k : Nat) (fit : o + k ≤ 104) (own : ∀ i, o ≤ i → i < o + k →
      i < 36 ∨ 40 ≤ i ∧ i < 76) :
      readLE out (b + word o) k = readLE m (a + word o) k := moved.field o k fit own
  have inner : Shown p.readable 8 (b + 40#64, 32) := ⟨by
    have := record.aligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    omega, (shown_slice (o := 40) record (by decide)).read⟩
  have length := x.prevout.txid.length_val
  refine ⟨shut_given record fun _ => .inr, ?_, (field 32 4 (by decide) (by omega)).trans vout,
    Tighter.script (shut_tighter ?_) (all _ out inner (fun i lt _ => ?_) keep),
    (field 72 4 (by decide) (by omega)).trans sequence⟩
  · have := moved.spells (bytes := x.prevout.txid.bytes) 0
      (by change _ ≤ 104; rw [Hash256.bytes, length]; decide)
      (fun i _ lt => .inl (by rw [Hash256.bytes, length] at lt; omega)) (by simpa [word] using txid)
    simpa [word] using this
  · rintro y (mem | hit)
    · exact .inl mem
    · exact .inr (part y hit)
  · have lt : i < 32 := lt
    have byte := moved (40 + i) (by change 40 + i < 104; omega) (.inr (by omega))
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte

/-- The decoder of an input. -/
private theorem input_parts : Codec.decode (α := TxIn) bs =
    (Codec.decode (α := Hash256) bs).bind fun h => (Codec.decode (α := UInt32) h.2).bind fun n =>
      (Codec.decode (α := CountedList UInt8) n.2).bind fun s =>
        (Codec.decode (α := UInt32) s.2).map fun q => (⟨⟨h.1, n.1⟩, ⟨s.1⟩, q.1⟩, q.2) := by
  change ((((Codec.decode (α := Hash256) bs).bind fun h =>
    (Codec.decode (α := UInt32) h.2).bind fun n => some ((h.1, n.1), n.2)).map
      fun y => ((⟨y.1.1, y.1.2⟩ : OutPoint), y.2)).bind fun o =>
    ((((Codec.decode (α := CountedList UInt8) o.2).map
      fun y => ((⟨y.1⟩ : Script), y.2)).bind fun s =>
        (Codec.decode (α := UInt32) s.2).bind fun q => some ((s.1, q.1), q.2))).bind fun t =>
          some ((o.1, t.1), t.2)).map (fun y => ((⟨y.1.1, y.1.2.1, y.1.2.2⟩ : TxIn), y.2)) = _
  cases Codec.decode (α := Hash256) bs with
  | none => rfl
  | some h =>
    simp only [Option.bind_some]
    cases Codec.decode (α := UInt32) h.2 with
    | none => rfl
    | some n =>
      simp only [Option.bind_some, Option.map_some]
      cases Codec.decode (α := CountedList UInt8) n.2 with
      | none => rfl
      | some s =>
        simp only [Option.bind_some, Option.map_some]
        cases Codec.decode (α := UInt32) s.2 <;> rfl

/-- The decoder refuses an input that ends too early or whose script is refused. -/
theorem input_none (few : bs.length < 36 ∨ readBytes (bs.drop 36) = none ∨
      ∃ xs rest, readBytes (bs.drop 36) = some (xs, rest) ∧ rest.length < 4)
    (small : bs.length ≤ sizeLimit) : Codec.decode (α := TxIn) bs = none := by
  rw [input_parts]
  by_cases one : 32 ≤ bs.length
  swap
  · rw [hash_none (by omega)]
    rfl
  obtain ⟨h, found, _⟩ := hash_some one
  rw [found, Option.bind_some]
  by_cases two : 4 ≤ (bs.drop 32).length
  swap
  · rw [word32_none (Nat.not_le.mp two)]
    rfl
  obtain ⟨n, found, _⟩ := word32_some two
  rw [found, Option.bind_some, List.drop_drop]
  rw [List.length_drop] at two
  rcases few with few | none | ⟨xs, rest, some, few⟩
  · omega
  · rw [bytes_none (by rw [List.length_drop]; omega) none]
    rfl
  · obtain ⟨y, _, found⟩ := bytes_some some
    rw [found, Option.bind_some, word32_none few]
    rfl

/-- The decoder accepts any other input. The parts in memory are its fields. -/
theorem input_some (enough : 36 ≤ bs.length) (found : readBytes (bs.drop 36) = some (xs, rest))
    (more : 4 ≤ rest.length) : ∃ x : TxIn, Codec.decode bs = some (x, rest.drop 4) ∧
      x.prevout.txid.bytes = bs.take 32 ∧ x.scriptSig.code.val = xs ∧
      (∀ a m, Spells a ((bs.drop 32).take 4) m →
        readLE m a 4 = x.prevout.vout.toBitVec.setWidth 64) ∧
      ∀ a m, Spells a (rest.take 4) m → readLE m a 4 = x.sequence.toBitVec.setWidth 64 := by
  obtain ⟨h, one, txid⟩ := hash_some (bs := bs) (by omega)
  obtain ⟨n, two, vout⟩ := word32_some (bs := bs.drop 32) (by rw [List.length_drop]; omega)
  obtain ⟨y, script, three⟩ := bytes_some found
  obtain ⟨q, four, sequence⟩ := word32_some more
  refine ⟨⟨⟨h, n⟩, ⟨y⟩, q⟩, ?_, txid, script, vout, sequence⟩
  rw [input_parts, one, Option.bind_some, two, Option.bind_some, List.drop_drop, three,
    Option.bind_some, four]
  rfl

end BtcLean.Impl.ISA.RV64.Parse
