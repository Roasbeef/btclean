import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.Spend.ZeroSignatureEncoding

/-!
  # Recognizing a P2PKH unlocking pair from its bytes

  Token.readAll alone can stop before a malformed suffix. We require
  its two token widths to account for the whole script. The first
  opcode must push data, since small integer opcodes have no payload
  yet put a nonempty number on the stack.

  Checked claims:
  * The pair domain is exactly two complete, bounded data pushes with a nonempty key.
  * An empty first payload forces one of the four zero-length encodings.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashPushes

open BtcLean.Script

variable {bytes : List UInt8} {signature key : Token}

/-- A complete pair belongs to the push loop exactly when its first
opcode is a data push, both payloads fit and the key is nonempty. -/
theorem pair_iff : KeyHashPushes bytes [signature, key] ↔
    Parses bytes ∧ Token.readAll bytes = [signature, key] ∧
      signature.opcode.toNat ≤ 78 ∧ signature.data.length ≤ 520 ∧
      0 < key.data.length ∧ key.data.length ≤ 520 := by
  constructor
  · intro seq
    have pos : 0 < bytes.length :=
      List.length_pos_iff.mpr fun nil => by cases seq.nil_iff.mp nil
    obtain ⟨token, _, _, pair, _, _, hi, bound, _⟩ := seq.first pos
    have eq := (List.cons.inj pair).1
    subst token
    exact ⟨seq.parses, seq.readAll, hi, bound, seq.keyBounds⟩
  rintro ⟨parsed, tokens, hi, bound, bounds⟩
  cases bytes with
  | nil => simp [Token.readAll] at tokens
  | cons op tail =>
    obtain ⟨token, rest, read, complete⟩ := (parses_cons ..).mp parsed
    rw [Token.readAll_of_read_some read] at tokens
    obtain ⟨rfl, more⟩ := List.cons.inj tokens
    have last : PushSequence rest [key] :=
      ⟨complete, more, by simpa using bounds⟩
    by_cases empty : token.data = []
    · have code := (Token.read_consumes read).1
      have zero : token = ⟨op, []⟩ := by rw [← code, ← empty]
      subst token
      exact .inr ⟨op, key, rfl, tail, rest, rfl, hi, read, last⟩
    exact .inl (.cons read (List.length_pos_iff.mpr empty) bound last)

/-- A zero-length signature in a recognized pair has one of the four
zero-length headers, and the entire remaining script pushes the key. -/
theorem zero (seq : KeyHashPushes bytes [signature, key]) (empty : signature.data = []) :
    ∃ suffix, PushSequence suffix [key] ∧
      ((signature.opcode = 0 ∧ bytes = 0 :: suffix) ∨
       (signature.opcode = 76 ∧ bytes = 76 :: 0 :: suffix) ∨
       (signature.opcode = 77 ∧ bytes = 77 :: 0 :: 0 :: suffix) ∨
       (signature.opcode = 78 ∧ bytes = 78 :: 0 :: 0 :: 0 :: 0 :: suffix)) := by
  rcases seq with regular | ⟨op, other, same, push⟩
  · have pos := (regular.bounds signature (by simp)).1
    simp [empty] at pos
  obtain ⟨rfl, tail⟩ := List.cons.inj same
  obtain ⟨rfl, _⟩ := List.cons.inj tail
  exact ZeroSignaturePush.encodings.mp push

end BtcLean.Impl.ISA.Spend.KeyHashPushes
