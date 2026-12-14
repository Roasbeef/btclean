import BtcLean.Impl.ISA.RV64.ExecuteReadStep

/-!
  # Nonempty payloads and the next Step cursor on RV64

  A valid nonempty push has room beyond its header. The published
  pointer is therefore the address of the first payload byte, with
  no wrap even if the script starts at address zero.

  Checked claims:
  * The pointer passed to executeOpcode is nonzero and the entire
    represented payload is readable. Its capacity covers those bytes.
  * The token's full size determines the input for a further call
    at a nonempty suffix, regardless of the two engine counters.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- A nonempty push forwards a nonzero pointer to the first byte
after the complete header, with the exact length, remaining capacity
and accessible payload. -/
theorem ReadPath.payload
    (path : ReadPath p sp vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p sp vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (positive : 0 < token.data.length) :
    let start := pos + 1 + Script.Token.lengthFieldSize token.opcode
    t.regs 12 = data + word start ∧ t.regs 12 ≠ 0 ∧
    t.regs 13 = word token.data.length ∧ t.regs 14 = word (cap - start) ∧
    (t.regs 13).toNat ≤ (t.regs 14).toNat ∧ Span p.readable (t.regs 12) token.data.length ∧
    ∀ i (hi : i < token.data.length), t.mem (t.regs 12 + word i) = token.data[i].toBitVec := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, post⟩ := path
  obtain ⟨_, _, _, _, _, _, ptr, len, size, _, contents⟩ := call
  have wider : OpcodeTable.width token.opcode ≠ 1 := by
    intro one
    rw [(Script.Token.read_consumes parsed).1] at one
    rw [OpcodeTable.read_of_width_one _ _ one] at parsed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
    exact Nat.lt_irrefl 0 positive
  let start := pos + 1 + Script.Token.lengthFieldSize token.opcode
  have consumed := post.1
  unfold Script.Token.byteSize at consumed
  have full : start + token.data.length ≤ bytes.length := by unfold start; omega
  have room : start < cap := by omega
  have span := (layout.lookup pos inside).2.2.1
  rw [sliceBase, ite_eq_right wider, payloadBase_eq room] at ptr
  rw [sliceCapacity, ite_eq_right wider] at size
  refine ⟨ptr, ?_, len, size, ?_, ?_, contents⟩
  · rw [ptr]
    have space := span.1
    have lower : 0 < start := by unfold start; omega
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)] at eq
    exact (by omega : data.toNat + start ≠ 0) eq
  · rw [len, size]
    exact payload_capacity (full.trans fits) limit
  rw [ptr]
  exact span.field start token.data.length full

/-- The cursor, view and unprocessed bytes at the opcode call
agree on the next script position. If more bytes remain, the next
independent read starts after the complete token. -/
theorem ReadPost.remaining
    (post : ReadPost m out sp vm data bytes pos cap ordinal count token rest)
    (whole : Spend.Parses rest) :
    let next := pos + token.byteSize
    rest = bytes.drop next ∧ Spend.Parses (bytes.drop next) ∧
    Input out (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes next cap ∧
    (rest ≠ [] → ∃ (inside : next < bytes.length), ∃ later suffix,
      Script.Token.read bytes[next] (bytes.drop (next + 1)) = some (later, suffix) ∧
      Spend.Parses suffix) := by
  obtain ⟨size, published, _⟩ := post
  obtain ⟨_, tail, input, _⟩ := published
  rw [size] at tail input
  have valid := tail ▸ whole
  refine ⟨tail, valid, input, ?_⟩
  intro more
  have inside : pos + token.byteSize < bytes.length := by
    have pos' := List.length_pos_of_ne_nil more
    rw [tail, List.length_drop] at pos'
    omega
  exact ⟨inside, valid.read inside⟩

end BtcLean.Impl.ISA.RV64.Execute
