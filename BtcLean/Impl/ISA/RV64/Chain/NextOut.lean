import BtcLean.Impl.ISA.BlockRules.TokenRead
import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt

/-!
  # What the function Next of btcd's script tokenizer returns

  It returns true and stands behind the token, or it returns false. If the script
  does not end there, then it has stored an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Script
open Go

/-- A slice of a script with this data. An empty slice may have any address. -/
structure PushSlice (d : Word) (script data : List UInt8) (p len cap : Word) : Prop where
  /-- The length. -/
  len : len = BitVec.ofNat 64 data.length
  /-- The capacity. -/
  room : ∃ c, cap = BitVec.ofNat 64 c ∧ data.length ≤ c ∧ c < 2 ^ 63
  /-- The bytes lie in the script. -/
  place : data ≠ [] → ∃ k rest, k ≤ script.length ∧ script.drop k = data ++ rest ∧
    p = d + BitVec.ofNat 64 k

/-- The tokenizer at `t` shows this data of a push. -/
abbrev TokenData (heap : Memory) (t d : Word) (script data : List UInt8) : Prop :=
  PushSlice d script data (readLE heap (t + 48#64) 8) (readLE heap (t + 56#64) 8)
    (readLE heap (t + 64#64) 8)

/-- A token without data. -/
theorem TokenData.none {heap : Memory} {t d : Word} {script : List UInt8}
    (len : readLE heap (t + 56#64) 8 = 0#64) (room : readLE heap (t + 64#64) 8 = 0#64) :
    TokenData heap t d script [] :=
  ⟨len, ⟨0, room, Nat.le_refl 0, by omega⟩, fun any => absurd rfl any⟩

/-- The data of a token are the first `n` bytes of `body`, which begins at `k` in the script. -/
theorem TokenData.front {heap : Memory} {t d : Word} {script body : List UInt8} {n k c : Nat}
    (len : readLE heap (t + 56#64) 8 = BitVec.ofNat 64 n)
    (room : readLE heap (t + 64#64) 8 = BitVec.ofNat 64 c)
    (place : n ≠ 0 → readLE heap (t + 48#64) 8 = d + BitVec.ofNat 64 k) (enough : n ≤ body.length)
    (fits : n ≤ c) (big : c < 2 ^ 63) (low : k ≤ script.length) (here : script.drop k = body) :
    TokenData heap t d script (body.take n) := by
  have size : (body.take n).length = n := List.length_take_of_le enough
  refine ⟨by rw [size]; exact len, ⟨c, room, by rw [size]; exact fits, big⟩,
    fun any => ⟨k, body.drop n, low, ?_, place ?_⟩⟩
  · rw [here, List.take_append_drop]
  · rintro rfl
    exact any rfl

/-- The function Next has looked at the script from `off` on. It returns true if there is a
token. The tokenizer at `t` then points to the record of its opcode and to the data, and is
behind the token.
In this case the heap has lost no room. Otherwise the error is nil exactly at the end of the
script. -/
def NextOut (G : Program) (start : Memory) (t d : Word) (cap off : Nat) (script : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop :=
  (q 10 = 0#64 ∧ (∀ op tail, script.drop off = op :: tail → Token.read op tail = none) ∧
      (readLE heap (t + 72#64) 8 = 0#64 ↔ script.drop off = [])) ∨
    (q 10 = 1#64 ∧ ∃ op tail tok rest, script.drop off = op :: tail ∧
      Token.read op tail = some (tok, rest) ∧
      TokenizerAt heap t d cap script.length (off + tok.byteSize) ∧
      readLE heap (t + 40#64) 8 = opcodeRecord op ∧ G.heap.room start ≤ G.heap.room heap ∧
      TokenData heap t d script tok.data)

end BtcLean.Impl.ISA.RV64.Chain
