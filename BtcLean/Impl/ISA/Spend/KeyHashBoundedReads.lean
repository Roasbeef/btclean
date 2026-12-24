import BtcLean.Impl.ISA.Spend.KeyHashPushPair
import BtcLean.Impl.ISA.Spend.ZeroKeyPair

/-!
  # Two complete bounded P2PKH data pushes

  The token reader can stop at malformed input, so the two original
  token widths must cover the whole script. Both opcodes are at most
  78 and both payload lengths range from zero through 520. This excludes
  small integers, which the reader records with no payload.

  Checked claims:
  * These reads partition exactly into the existing nonempty-key and
    empty-key cases, retaining both original opcodes and payloads.
  * The two cases are disjoint even for nonminimal empty encodings.
  * The two token widths sum to the original length, at most 1,050 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

set_option autoImplicit false

/-- Exactly two data pushes account for the entire input. Each opcode
is at most 78 and each payload has at most 520 bytes, including zero. -/
def BoundedKeyHashReads (bytes : List UInt8) (signature key : Token) : Prop :=
  Parses bytes ∧ Token.readAll bytes = [signature, key] ∧
    signature.opcode.toNat ≤ 78 ∧ signature.data.length ≤ 520 ∧
    key.opcode.toNat ≤ 78 ∧ key.data.length ≤ 520

variable {bytes : List UInt8} {signature key : Token} {op : UInt8}

/-- The final nonempty key of a complete unlocking pair comes from
a data push with its original opcode in the range 1 through 78. -/
theorem KeyHashPushes.keyOpcode (seq : KeyHashPushes bytes [signature, key]) :
    1 ≤ key.opcode.toNat ∧ key.opcode.toNat ≤ 78 := by
  have pos : 0 < bytes.length :=
    List.length_pos_iff.mpr fun nil => by cases seq.nil_iff.mp nil
  obtain ⟨_, rest, _, pair, _, _, _, _, tail⟩ := seq.first pos
  obtain ⟨rfl, rfl⟩ := List.cons.inj pair
  cases rest with
  | nil => exact (List.cons_ne_nil _ _ (tail.nil_iff.mp rfl)).elim
  | cons code data =>
    obtain ⟨_, _, _, eq, read, positive, _⟩ := tail.read
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact pushBounds read positive

/-- The original complete reads select exactly the established pair
case or the empty key at its original opcode. -/
theorem BoundedKeyHashReads.pair_iff :
    BoundedKeyHashReads bytes signature key ↔
      KeyHashPushes bytes [signature, key] ∨
        (key.data = [] ∧ ZeroKeyPush bytes signature key.opcode) := by
  constructor
  · rintro ⟨parsed, tokens, push, bound, keyPush, limit⟩
    by_cases empty : key.data = []
    · refine .inr ⟨empty, ZeroKeyPush.pair_iff.mpr ⟨parsed, ?_, push, bound, keyPush⟩⟩
      rw [← empty]
      exact tokens
    exact .inl (KeyHashPushes.pair_iff.mpr
      ⟨parsed, tokens, push, bound, List.length_pos_iff.mpr empty, limit⟩)
  rintro (seq | ⟨empty, seq⟩)
  · obtain ⟨parsed, tokens, push, bound, _, limit⟩ := KeyHashPushes.pair_iff.mp seq
    exact ⟨parsed, tokens, push, bound, seq.keyOpcode.2, limit⟩
  obtain ⟨parsed, tokens, push, bound, keyPush⟩ := ZeroKeyPush.pair_iff.mp seq
  rw [← empty] at tokens
  exact ⟨parsed, tokens, push, bound, keyPush, by rw [empty]; decide⟩

/-- Two bounded complete data reads with either payload possibly empty
suffice to select the existing proof for their original key. -/
theorem boundedKeyHash_of_reads (parsed : Parses bytes)
    (tokens : Token.readAll bytes = [signature, key])
    (push : signature.opcode.toNat ≤ 78) (bound : signature.data.length ≤ 520)
    (keyPush : key.opcode.toNat ≤ 78) (limit : key.data.length ≤ 520) :
    KeyHashPushes bytes [signature, key] ∨
      (key.data = [] ∧ ZeroKeyPush bytes signature key.opcode) :=
  BoundedKeyHashReads.pair_iff.mp ⟨parsed, tokens, push, bound, keyPush, limit⟩

/-- A nonempty-key pair cannot also be read as an empty-key pair
with any spelling of the last opcode. -/
theorem KeyHashPushes.not_zeroKeyPush (seq : KeyHashPushes bytes [signature, key]) :
    ¬ ZeroKeyPush bytes signature op := by
  intro empty
  have same := seq.readAll.symm.trans empty.readAll
  have eq := (List.cons.inj (List.cons.inj same).2).1
  have pos := seq.keyBounds.1
  rw [eq] at pos
  exact Nat.lt_irrefl 0 pos

/-- The two original widths account for every script byte, with a
maximum of two five-byte headers and two 520-byte payloads. -/
theorem BoundedKeyHashReads.length (reads : BoundedKeyHashReads bytes signature key) :
    bytes.length = signature.byteSize + key.byteSize ∧ bytes.length ≤ 1050 := by
  have frame := reads.1
  rw [Parses, reads.2.1] at frame
  refine ⟨by simpa using frame.symm, ?_⟩
  rcases BoundedKeyHashReads.pair_iff.mp reads with seq | ⟨_, seq⟩
  · exact seq.pairLength
  exact seq.length.trans (by decide)

end BtcLean.Impl.ISA.Spend
