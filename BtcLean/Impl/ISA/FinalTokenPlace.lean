import BtcLean.Impl.ISA.FinalToken
import BtcLean.Script.Spend.EcdsaScripts
import BtcLean.Script.Spend.WitnessProgram

/-!
# The place of a witness program in the push that holds it

A P2SH input for a nested witness program is one direct push of the redeem script.

Checked claims:

* `nested_shape`: the push has one length byte, it is the only token of the input script,
  and its data is the redeem script.
* `place_one`: the bytes of the redeem script occur at the second byte of the input
  script and at no other place.
-/

namespace BtcLean.Impl.ISA.FinalToken

open BtcLean.Script (Token isPushOnly pushEncoding witnessProgram?)

variable {sig redeem program : List UInt8} {ver : Nat}

/-- The second byte of a witness program script gives the length of the program. -/
private theorem second (found : Script.witnessProgram? redeem = some (ver, program)) :
    ∃ op size, redeem = op :: size :: program ∧ 4 ≤ redeem.length ∧ redeem.length ≤ 42 ∧
      size.toNat + 2 = redeem.length := by
  match redeem with
  | [] | [_] => simp [Script.witnessProgram?] at found
  | op :: size :: rest =>
    rw [Script.witnessProgram?] at found
    split at found
    case isFalse => contradiction
    case isTrue range =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨op, size, rfl, range.1, range.2.1, range.2.2.2⟩

/-- What the shortest push of a witness program looks like. -/
theorem nested_shape (found : witnessProgram? redeem = some (ver, program)) :
    (4 ≤ redeem.length ∧ redeem.length ≤ 42) ∧
      pushEncoding redeem = UInt8.ofNat redeem.length :: redeem ∧
      Token.readAll (pushEncoding redeem) = [⟨UInt8.ofNat redeem.length, redeem⟩] ∧
      isPushOnly (pushEncoding redeem) = true ∧ (last (pushEncoding redeem)).data = redeem := by
  obtain ⟨-, -, -, low, high, -⟩ := second found
  have shape : pushEncoding redeem = UInt8.ofNat redeem.length :: redeem := by
    unfold pushEncoding
    exact ite_eq_left (by omega)
  have read := Token.read_pushEncoding (data := redeem) (by omega) []
  rw [List.append_nil] at read
  have tokens : Token.readAll (pushEncoding redeem) = [⟨UInt8.ofNat redeem.length, redeem⟩] := by
    rw [shape, Token.readAll_of_read_some read, Token.readAll]
  have only := Script.isPushOnly_pushes [redeem] (by simpa using (by omega : redeem.length ≤ 520))
  exact ⟨⟨low, high⟩, shape, tokens, by simpa using only, by rw [last, tokens]; rfl⟩

/-- If a script is one direct push of a witness program, then the program is in no other
place of the script. -/
theorem place_one {k : Nat} (found : Script.witnessProgram? redeem = some (ver, program))
    (single : sig = UInt8.ofNat redeem.length :: redeem) (inside : k + redeem.length ≤ sig.length)
    (bytes : redeem = (sig.drop k).take redeem.length) : k = 1 := by
  obtain ⟨op, size, eq, low, high, count⟩ := second found
  have total : sig.length = redeem.length + 1 := by rw [single]; simp
  by_contra other
  obtain rfl : k = 0 := by omega
  have first (i : Nat) (lt : i < redeem.length) : redeem[i] = sig[i]'(by omega) := by
    rw [List.getElem_of_eq bytes, List.getElem_take, List.getElem_drop]
    simp
  have zero := first 0 (by omega)
  have next := first 1 (by omega)
  simp only [single, List.getElem_cons_zero, List.getElem_cons_succ] at zero next
  rw [zero] at next
  have here : redeem[1] = size := by simp [eq]
  have := congrArg UInt8.toNat (here.symm.trans next)
  rw [UInt8.toNat_ofNat'] at this
  omega

end BtcLean.Impl.ISA.FinalToken
