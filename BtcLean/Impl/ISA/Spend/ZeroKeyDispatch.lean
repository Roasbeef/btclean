import BtcLean.Impl.ISA.Spend.ZeroKeyPush

/-!
  # The two dispatches for an empty public key

  OP_0 produces a nil slice. An empty PUSHDATA still carries the
  address selected by the tokenizer. Each handler gets the actual
  opcode and payload from its read.

  Checked claims:
  * Each of the two complete reads selects either the ordinary data
    handler or exactly the token with opcode zero and empty payload.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- A bounded data opcode read from the script is either positive or
the nil push. In particular, opcode zero carries no bytes. -/
theorem dispatchOfRead {token : Token} {tail rest : List UInt8}
    (read : Token.read token.opcode tail = some (token, rest))
    (hi : token.opcode.toNat ≤ 78) :
    (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩ := by
  by_cases zero : token.opcode = 0
  · rw [zero] at read
    change some (⟨0, []⟩, tail) = some (token, rest) at read
    exact .inr (Prod.mk.inj (Option.some.inj read)).1.symm
  exact .inl ⟨Nat.pos_of_ne_zero (fun h => zero (UInt8.toNat_inj.mp h)), hi⟩

/-- Reading the unlocking script once leaves the full empty-key
encoding. Both opcodes select their actual data handlers. -/
theorem ZeroKeyPush.dispatch {bytes : List UInt8} {signature : Token} {op : UInt8}
    (seq : ZeroKeyPush bytes signature op) (present : 0 < bytes.length) :
    ∃ tail, Token.read bytes[0] (bytes.drop 1) = some (signature, op :: tail) ∧
      ((1 ≤ signature.opcode.toNat ∧ signature.opcode.toNat ≤ 78) ∨ signature = ⟨0, []⟩) ∧
      signature.data.length ≤ 520 ∧ Token.read op tail = some (⟨op, []⟩, []) ∧
      ((1 ≤ op.toNat ∧ op.toNat ≤ 78) ∨ (⟨op, []⟩ : Token) = ⟨0, []⟩) := by
  obtain ⟨_, tail, rfl, hi, bound, first, last, read⟩ := seq
  exact ⟨tail, first, dispatchOfRead first hi, bound, read,
    dispatchOfRead (token := ⟨op, []⟩) read last⟩

end BtcLean.Impl.ISA.Spend
