import BtcLean.Impl.ISA.RV64.Parse.WordRead
import BtcLean.Impl.ISA.RV64.Parse.StreamAt

/-!
  # The decoder of a header and the bytes in memory

  Checked claims:
  * `header_none`: the decoder refuses fewer than 80 bytes.
  * `header_fields`: it accepts 80 bytes, and each field depends on its own bytes.
  * `header_some`: it accepts 80 bytes, and a copy of them in memory has the
    fields of the header at their places.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Serialize
open Chain Wide

variable {bs : List UInt8}

/-- Too few bytes for a header. -/
theorem header_none (few : bs.length < 80) : Codec.decode (α := BlockHeader) bs = none := by
  cases found : Codec.decode (α := BlockHeader) bs with
  | none => rfl
  | some y =>
    have := congrArg List.length (Codec.decode_canonical _ _ _ found)
    rw [List.length_append, BlockHeader.encode_length] at this
    omega

/-- The fields of a header, each in terms of its own bytes. -/
theorem header_fields (enough : 80 ≤ bs.length) : ∃ x : BlockHeader,
    Codec.decode bs = some (x, bs.drop 80) ∧
      (∀ a m, Spells a (bs.take 4) m → readLE m a 4 = x.version.toBitVec.setWidth 64) ∧
      x.prevBlockHash.bytes = (bs.drop 4).take 32 ∧ x.merkleRoot.bytes = (bs.drop 36).take 32 ∧
      (∀ a m, Spells a ((bs.drop 68).take 4) m → readLE m a 4 = x.time.toBitVec.setWidth 64) ∧
      (∀ a m, Spells a ((bs.drop 72).take 4) m → readLE m a 4 = x.bits.toBitVec.setWidth 64) ∧
      ∀ a m, Spells a ((bs.drop 76).take 4) m → readLE m a 4 = x.nonce.toBitVec.setWidth 64 := by
  obtain ⟨version, one, first⟩ := word32_some (bs := bs) (by omega)
  obtain ⟨previous, two, second⟩ := hash_some (bs := bs.drop 4) (by rw [List.length_drop]; omega)
  obtain ⟨root, three, third⟩ := hash_some (bs := bs.drop 36) (by rw [List.length_drop]; omega)
  obtain ⟨time, four, fourth⟩ := word32_some (bs := bs.drop 68) (by rw [List.length_drop]; omega)
  obtain ⟨bits, five, fifth⟩ := word32_some (bs := bs.drop 72) (by rw [List.length_drop]; omega)
  obtain ⟨nonce, six, sixth⟩ := word32_some (bs := bs.drop 76) (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at two three four five six
  refine ⟨⟨version, previous, root, time, bits, nonce⟩, ?_, first, second, third, fourth, fifth,
    sixth⟩
  have parts : bs = Codec.encode (BlockHeader.mk version previous root time bits nonce) ++
      bs.drop 80 := by
    change _ = (Codec.encode version ++ (Codec.encode previous ++ (Codec.encode root ++
      (Codec.encode time ++ (Codec.encode bits ++ Codec.encode nonce))))) ++ bs.drop 80
    simp only [List.append_assoc]
    rw [← Codec.decode_canonical _ _ _ six, ← Codec.decode_canonical _ _ _ five,
      ← Codec.decode_canonical _ _ _ four, ← Codec.decode_canonical _ _ _ three,
      ← Codec.decode_canonical _ _ _ two, ← Codec.decode_canonical _ _ _ one]
  have := Codec.decode_encode (BlockHeader.mk version previous root time bits nonce) (bs.drop 80)
  rwa [← parts] at this

/-- The fields of a header in a copy of its bytes. -/
theorem header_some (enough : 80 ≤ bs.length) : ∃ x : BlockHeader,
    Codec.decode bs = some (x, bs.drop 80) ∧ ∀ a m, Spells a (bs.take 80) m →
      readLE m a 4 = x.version.toBitVec.setWidth 64 ∧
      Spells (a + 4#64) x.prevBlockHash.bytes m ∧ Spells (a + 36#64) x.merkleRoot.bytes m ∧
      readLE m (a + 68#64) 4 = x.time.toBitVec.setWidth 64 ∧
      readLE m (a + 72#64) 4 = x.bits.toBitVec.setWidth 64 ∧
      readLE m (a + 76#64) 4 = x.nonce.toBitVec.setWidth 64 := by
  obtain ⟨x, found, first, second, third, fourth, fifth, sixth⟩ := header_fields enough
  refine ⟨x, found, fun a m text => ?_⟩
  have piece (o n : Nat) (fit : o + n ≤ 80) :
      Spells (a + BitVec.ofNat 64 o) ((bs.drop o).take n) m := by
    have := (text.drop o).take n
    rwa [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at this
  have head := piece 0 4 (by decide)
  rw [BitVec.add_zero, List.drop_zero] at head
  exact ⟨first a m head, by rw [second]; exact piece 4 32 (by decide),
    by rw [third]; exact piece 36 32 (by decide), fourth _ m (piece 68 4 (by decide)),
    fifth _ m (piece 72 4 (by decide)), sixth _ m (piece 76 4 (by decide))⟩

end BtcLean.Impl.ISA.RV64.Parse
