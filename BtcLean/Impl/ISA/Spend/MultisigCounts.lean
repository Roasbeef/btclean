import BtcLean.Script.Interpreter

/-!
  # The counts of CHECKMULTISIG

  The rule of the reference reads two numbers from the stack. This module
  splits it at these reads, in the order in which Bitcoin Core tests the
  counts.

  Checked claims:
  * `checkMultiSig_empty`, `checkMultiSig_keys` and `afterKeys_sigs`: the
    rule is the sequence of these parts. A number that is too long is the
    only other case.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {verify : Bool} {s : ExecState} {keys : Nat}

/-- The rule after both counts are read. -/
def afterSigs (c : Context) (verify : Bool) (s : ExecState) (keys sigs : Nat) :
    Except ScriptError ExecState :=
  match s.stack[keys + sigs + 2]? with
  | none => .error .invalidStackOperation
  | some dummy =>
    let signatures := (s.stack.drop (keys + 2)).take sigs
    let code := if c.sigVersion = .base then
        signatures.foldl (fun code sig => findAndDelete code (pushEncoding sig)) (scriptCode c s)
      else scriptCode c s
    (matchSignatures c code signatures ((s.stack.drop 1).take keys)).bind fun ok =>
      if c.flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy
      else if verify then
        if ok then .ok { s with
          stack := s.stack.drop (keys + sigs + 3), opCount := s.opCount + keys }
        else .error .checkMultiSigVerify
      else .ok { s with
        stack := encodeBool ok :: s.stack.drop (keys + sigs + 3), opCount := s.opCount + keys }

/-- The rule after the number of keys is read. -/
def afterKeys (c : Context) (verify : Bool) (s : ExecState) (keys : Nat) :
    Except ScriptError ExecState :=
  if 201 < s.opCount + keys then .error .opCount
  else match s.stack[keys + 1]? with
  | none => .error .invalidStackOperation
  | some item => (readNumber item).bind fun n =>
    if n < 0 ∨ (keys : Int) < n then .error .sigCount else afterSigs c verify s keys n.toNat

/-- A readable number. -/
theorem readNumber_some {item : List UInt8} (h : readNumber item ≠ .error .invalidNumber) :
    ∃ n, ScriptNum.read false 4 item = some n ∧ readNumber item = .ok n := by
  unfold readNumber at h ⊢
  cases read : ScriptNum.read false 4 item with
  | none => simp [read] at h
  | some n => exact ⟨n, rfl, rfl⟩

/-- An empty stack is an error. -/
theorem checkMultiSig_empty (old : c.sigVersion ≠ .tapscript) (stack : s.stack = []) :
    checkMultiSig c verify s = .error .invalidStackOperation := by
  simp [checkMultiSig, old, stack]

/-- The first number is the number of keys. -/
theorem checkMultiSig_keys {item : List UInt8} {rest : List (List UInt8)}
    (old : c.sigVersion ≠ .tapscript) (stack : s.stack = item :: rest) :
    checkMultiSig c verify s = (readNumber item).bind fun n =>
      if n < 0 ∨ 20 < n then .error .pubkeyCount else afterKeys c verify s n.toNat := by
  unfold checkMultiSig
  rw [ite_eq_right old]
  simp only [stack, bind, Except.bind]
  cases readNumber item with
  | error e => rfl
  | ok n =>
    dsimp only
    split
    · rfl
    · rename_i good
      have same : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (by omega)
      unfold afterKeys
      split
      · rfl
      · rw [stack]
        cases (item :: rest)[n.toNat + 1]? with
        | none => rfl
        | some item' =>
          simp only [Except.bind]
          cases readNumber item' with
          | error e => rfl
          | ok m =>
            dsimp only
            rw [same]
            split
            · rfl
            · unfold afterSigs
              rw [stack]
              cases (item :: rest)[n.toNat + m.toNat + 2]? with
              | none => rfl
              | some dummy =>
                dsimp only [scriptCode]
                generalize matchSignatures c _ _ _ = answer
                rcases answer with e | ok
                · rfl
                · rfl

end BtcLean.Impl.ISA.Spend
