import BtcLean.Impl.ISA.Field

/-!
  # A common result for every successful Script token

  The scanner needs to continue on the exact unconsumed suffix. The
  interpreter also reads the token's data through the new slice pointer.

  Checked claims:
  * A successful Lean read implies one of the three machine paths and
    supplies the corresponding length bound.
  * The one-byte and both push results produce the same representation
    of the parser's output and preserve the inputs for the next call.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView advanceCursor publishOne)
open BtcLean.Script

variable {m out : Memory} {tok data slot base hits flag : Word} {bytes rest : List UInt8}
  {pos cap : Nat} {token : Token} {op : UInt8}

/-- Every byte selects a one-byte token, a nonempty direct push or one
of the three PUSHDATA widths. -/
theorem width_cases (op : UInt8) :
    OpcodeTable.width op = 1 ∨ (1 ≤ op.toNat ∧ op.toNat ≤ 75) ∨ ∃ k, Prefix op k := by
  by_cases small : op.toNat ≤ 75
  · by_cases zero : op.toNat = 0
    · left
      rw [direct_width small, zero]
      rfl
    exact .inr (.inl ⟨by omega, small⟩)
  by_cases a : op = 0x4c
  · exact .inr (.inr ⟨1, .inl ⟨a, rfl⟩⟩)
  by_cases b : op = 0x4d
  · exact .inr (.inr ⟨2, .inr (.inl ⟨b, rfl⟩)⟩)
  by_cases c : op = 0x4e
  · exact .inr (.inr ⟨4, .inr (.inr ⟨c, rfl⟩)⟩)
  left
  simp [OpcodeTable.width, Token.directPushLength, Token.lengthFieldSize, small, a, b, c]

/-- A successful parse at a live cursor implies all length checks for
the selected machine path, including the entire prefixed payload. -/
theorem success_cases (view : ScriptView m tok data bytes pos) (lt : pos < bytes.length)
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest)) :
    OpcodeTable.width op = 1 ∨
      (1 ≤ op.toNat ∧ op.toNat ≤ 75 ∧ op.toNat ≤ bytes.length - (pos + 1)) ∨
      ∃ k, Prefix op k ∧ pos + 1 + k + payloadLen m data pos k ≤ bytes.length := by
  rcases width_cases op with one | ⟨lo, small⟩ | ⟨k, p⟩
  · exact .inl one
  · refine .inr (.inl ⟨lo, small, ?_⟩)
    rw [read_direct small, List.length_drop] at parsed
    split at parsed <;> first | assumption | contradiction
  · refine .inr (.inr ⟨k, p, ?_⟩)
    rw [(read_prefixed view p).2] at parsed
    split at parsed
    · omega
    · contradiction

/-- The new cursor and slice represent the given parser result. The next
call sees the same script, capacity, tables and disabled barrier. -/
def Published (before after : Memory) (tok data slot base hits flag : Word)
    (bytes : List UInt8) (pos cap : Nat) (token : Token) (rest : List UInt8) : Prop :=
  let next := bytes.length - rest.length
  pos < next ∧ rest = bytes.drop next ∧
  Input after tok data slot base hits flag bytes next cap ∧
  (readLE after (tok + 32) 4).truncate 32 = (readLE before (tok + 32) 4).truncate 32 + 1 ∧
  readLE after (tok + 40) 8 = record base token.opcode ∧
  readLE after (tok + 56) 8 = word token.data.length ∧
  ∀ (i : Nat) (hi : i < token.data.length),
    after (readLE after (tok + 48) 8 + word i) = token.data[i].toBitVec

/-- A one-byte publication has a nil slice and advances past just the opcode. -/
theorem published_one {heap : Memory} (lt : pos < bytes.length)
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (input : Input heap tok data slot base hits flag bytes pos cap)
    (off : DisjointRead tok 88 flag 4)
    (mem : out = oneMemory heap tok pos (record base op))
    (result : OneResult m out tok data slot base hits bytes pos op) :
    Published m out tok data slot base hits flag bytes pos cap token rest := by
  obtain ⟨read, view, live, ord, ptr, _, len, _, clear⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have next : bytes.length - (bytes.drop (pos + 1)).length = pos + 1 := by
    rw [List.length_drop]
    omega
  unfold Published
  rw [next]
  refine ⟨by omega, rfl, ⟨view, live, ?_, clear, ?_⟩, ord, ptr, len, ?_⟩
  · rw [mem]
    dsimp only [oneMemory, advanceCursor, publishOne, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact input.capacity
  · rw [mem, oneMemory_read off]
    exact input.disabled
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)

/-- A complete push publishes every byte of the parser's payload and
advances past the header and payload, even when the payload is empty. -/
theorem published_slice {start n : Nat} {address : Word}
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (skip : pos < start) (full : start + n ≤ bytes.length)
    (result : SliceResult m out tok data slot base hits flag bytes pos cap start n op address) :
    Published m out tok data slot base hits flag bytes pos cap token rest := by
  obtain ⟨read, ready, ord, ptr, basePtr, len, _, body⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have next : bytes.length - (bytes.drop (start + n)).length = start + n := by
    rw [List.length_drop]
    omega
  unfold Published
  rw [next]
  refine ⟨by omega, rfl, ready, ord, ptr, len, ?_⟩
  rw [basePtr]
  exact body

end BtcLean.Impl.ISA.Tokenizer
