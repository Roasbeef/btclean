import BtcLean.Impl.ISA.Spend.ScriptCodeDeleted
import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # Script code is never empty

  FindAndDelete removes only pushes of the signature. The opcode that asked
  for the signature check is not a push, so it stays in the script code.
  The signing routine can then rely on at least one byte.

  Checked claims:
  * A script that reads an OP_CHECKSIG has nonempty legacy script code.
  * A script of one key push and OP_CHECKSIG is clean.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter
open BtcLean.Script.Sighash (countCodeSeparators)

variable {script signature : List UInt8} {version : SigVersion} {key : Token}

/-- Removing leading pushes keeps every later OP_CHECKSIG. -/
theorem dropRepeatedPrefix_checkSig (small : signature.length ≤ 520)
    (h : (⟨0xac, []⟩ : Token) ∈ Token.readAll script) :
    (⟨0xac, []⟩ : Token) ∈ Token.readAll (dropRepeatedPrefix (pushEncoding signature) script) := by
  induction script using dropRepeatedPrefix.induct (pushEncoding signature) with
  | case1 bytes found ih =>
    rw [dropRepeatedPrefix, dite_eq_left found]
    apply ih
    obtain ⟨more, rfl⟩ := List.isPrefixOf_iff_prefix.mp found.2
    rw [List.drop_left]
    obtain ⟨op, tail, eq, push, read⟩ := read_pushEncoding small
    have full := Token.read_append (extra := more) read
    rw [eq, List.cons_append, Token.readAll_of_read_some full] at h
    rcases List.mem_cons.mp h with same | rest
    · have : op = 0xac := (congrArg Token.opcode same).symm
      subst op
      exact absurd push (by decide)
    simpa using rest
  | case2 bytes no =>
    rw [dropRepeatedPrefix, dite_eq_right no]
    exact h

/-- The script code keeps an OP_CHECKSIG of the script, so it is not empty. -/
theorem scriptCode_pos (small : signature.length ≤ 520)
    (h : (⟨0xac, []⟩ : Token) ∈ Token.readAll script) :
    0 < (ecdsaScriptCode version script signature).length := by
  have nonempty : ∀ bytes : List UInt8, (⟨0xac, []⟩ : Token) ∈ Token.readAll bytes →
      bytes ≠ [] := by
    rintro _ member rfl
    simp [Token.readAll] at member
  apply List.length_pos_iff.mpr
  unfold ecdsaScriptCode findAndDelete
  split
  · split
    · exact nonempty _ h
    have kept := nonempty _ (dropRepeatedPrefix_checkSig small h)
    rw [findAndDeleteFrom]
    split
    · contradiction
    split
    · simp
    rename_i _ _ _ _ _ _ read
    have progress := Token.read_progress read
    intro empty
    have := congrArg List.length empty
    simp only [List.length_append, List.length_take, List.length_cons,
      List.length_nil] at this progress
    omega
  exact nonempty _ h

/-- A key push followed by OP_CHECKSIG parses without a separator. -/
theorem KeyScript.clean (lock : KeyScript script key) : Clean script := by
  have push := lock.2.2.1
  obtain ⟨tail, rfl, read⟩ := lock.read
  have last : Token.read 0xac [] = some (⟨0xac, []⟩, []) := Token.read_of_lt (by decide) []
  refine (clean_cons read).mpr ⟨?_, (clean_cons last).mpr ⟨by decide, parses_nil, by
    simp [countCodeSeparators]⟩⟩
  rintro same
  rw [same] at push
  exact absurd push (by decide)

end BtcLean.Impl.ISA.Spend
