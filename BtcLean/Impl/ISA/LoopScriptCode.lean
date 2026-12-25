import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.LoopEngine
import BtcLean.Impl.ISA.WitnessScriptCode
import BtcLean.Script.SigOps.Count

/-!
  # The script code of a running signature opcode

  btcd's BIP143 serializer replaces a script code with the form of a P2WPKH
  program. Such a script code has only the opcode OP_0 and a data push. The
  script code of a running signature opcode contains this opcode itself.

  Checked claims:
  * A script code that contains a signature opcode does not have the form of a
    P2WPKH program.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (Token)

variable {raw : List UInt8} {op : UInt8}

/-- A P2WPKH program has two tokens. -/
theorem keyHash_tokens (form : WitnessScriptCode.KeyHash raw) :
    (Token.readAll raw).map Token.opcode = [0, 20] := by
  obtain ⟨size, zero, push⟩ := form
  match raw, size, zero, push with
  | a :: b :: rest, size, zero, push =>
    obtain rfl : a = 0 := by simpa using zero
    obtain rfl : b = 20 := by simpa using push
    have full : rest.length = 20 := by simpa using size
    have first : Token.read 0 (20 :: rest) = some (⟨0, []⟩, 20 :: rest) :=
      (Tokenizer.read_direct (by decide) _).trans (ite_eq_left (Nat.zero_le _))
    have second : Token.read 20 rest = some (⟨20, rest.take 20⟩, []) := by
      refine (Tokenizer.read_direct (by decide) _).trans ((ite_eq_left full.ge).trans ?_)
      rw [show rest.drop (UInt8.toNat 20) = [] from List.drop_eq_nil_of_le full.le]
      rfl
    rw [Token.readAll_of_read_some first, Token.readAll_of_read_some second, Token.readAll]
    rfl

/-- The script code of a running signature opcode is no P2WPKH program. -/
theorem not_keyHash (running : ∃ t ∈ Token.readAll raw, t.opcode = op) (bare : ¬Bare op) :
    ¬WitnessScriptCode.KeyHash raw := fun form => by
  obtain ⟨t, mem, rfl⟩ := running
  have one := List.mem_map_of_mem (f := Token.opcode) mem
  rw [keyHash_tokens form] at one
  refine bare (.inl ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with eq | eq <;> rw [eq] <;> decide

end BtcLean.Impl.ISA.Loop
