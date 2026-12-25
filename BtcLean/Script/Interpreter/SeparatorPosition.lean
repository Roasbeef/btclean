import BtcLean.Script.Interpreter.Properties
import Aesop

/-!
  # Which opcode moves the last code separator

  The signature hash of a legacy or SegWit v0 script starts after the last
  executed `OP_CODESEPARATOR` (`src/script/interpreter.cpp:1025-1036`, v28.0).

  Checked claims:
  * `Interpreter.execute_separator`: every other opcode keeps the separator.
  * `Interpreter.dispatch_separator`: after a loop iteration the separator is the
    old one, or it is at the end of the opcode of this iteration.
-/

namespace BtcLean.Script.Interpreter

/-- A one-operand numeric opcode keeps the last separator. -/
theorem unary_separator {f : Int → Int} {s s' : ExecState} (h : unary f s = .ok s') :
    s'.codeSeparator = s.codeSeparator := by
  unfold unary at h; aesop (add norm simp [bind, Except.bind])

/-- A two-operand numeric opcode keeps the last separator. -/
theorem binary_separator {f : Int → Int → Int} {s s' : ExecState} (h : binary f s = .ok s') :
    s'.codeSeparator = s.codeSeparator := by
  unfold binary at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_WITHIN` keeps the last separator. -/
theorem within_separator {s s' : ExecState} (h : within s = .ok s') :
    s'.codeSeparator = s.codeSeparator := by
  unfold within at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_PICK` and `OP_ROLL` keep the last separator. -/
theorem pickOrRoll_separator {roll : Bool} {s s' : ExecState} (h : pickOrRoll roll s = .ok s') :
    s'.codeSeparator = s.codeSeparator := by
  unfold pickOrRoll at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_CHECKMULTISIG` keeps the last separator. -/
theorem checkMultiSig_separator {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkMultiSig ctx verify s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold checkMultiSig at h; aesop (add norm simp [bind, Except.bind])

/-- A signature check keeps the last separator. -/
theorem checkSignature_separator {ctx : Context} {sig pubkey : List UInt8} {s : ExecState}
    {r : Bool × ExecState} (h : checkSignature ctx s sig pubkey = .ok r) :
    r.2.codeSeparator = s.codeSeparator := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

/-- `OP_CHECKSIG` keeps the last separator. -/
theorem checkSig_separator {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkSig ctx verify s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold checkSig at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      have := checkSignature_separator hr
      aesop
  · cases h

/-- `OP_CHECKSIGADD` keeps the last separator. -/
theorem checkSigAdd_separator {ctx : Context} {s s' : ExecState} (h : checkSigAdd ctx s = .ok s') :
    s'.codeSeparator = s.codeSeparator := by
  unfold checkSigAdd at h
  split at h
  · cases h
  · split at h
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i r hr
          have := checkSignature_separator hr
          aesop
    · cases h

/-- The conditional opcodes keep the last separator. -/
theorem conditional_separator {ctx : Context} {op : Opcode} {executing : Bool} {s s' : ExecState}
    (h : conditional ctx op executing s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold conditional at h; aesop

/-- `OP_CHECKLOCKTIMEVERIFY` keeps the last separator. -/
theorem checkLockTimeVerify_separator {ctx : Context} {s s' : ExecState}
    (h : checkLockTimeVerify ctx s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold checkLockTimeVerify at h; aesop

/-- `OP_CHECKSEQUENCEVERIFY` keeps the last separator. -/
theorem checkSequenceVerify_separator {ctx : Context} {s s' : ExecState}
    (h : checkSequenceVerify ctx s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold checkSequenceVerify at h; aesop

/-- Every opcode except `OP_CODESEPARATOR` keeps the last separator. -/
theorem execute_separator {ctx : Context} {data : List UInt8} {nextByte : Nat} {op : Opcode}
    {s s' : ExecState} (h : execute ctx data nextByte op s = .ok s')
    (other : op ≠ .codeSeparator) :
    s'.codeSeparator = s.codeSeparator := by
  cases op <;> simp only [execute] at h <;>
    first
    | exact absurd rfl other
    | (cases h; rfl)
    | exact unary_separator h | exact binary_separator h | exact within_separator h
    | exact pickOrRoll_separator h
    | exact checkSig_separator h | exact checkSigAdd_separator h
    | exact checkMultiSig_separator h
    | exact conditional_separator h | exact checkLockTimeVerify_separator h
    | exact checkSequenceVerify_separator h
    | (unfold verifyTop at h; aesop (config := { terminal := true }))
    | (unfold equal at h; aesop (config := { terminal := true }))
    | (unfold hashTop at h; aesop (config := { terminal := true }))
    | (unfold applyShuffle at h; aesop (config := { terminal := true }))
    | aesop (config := { terminal := true })
    | (cases h1 : binary (fun a b => boolNumber (a = b)) s with
       | error e => simp [h1, bind, Except.bind] at h
       | ok s1 =>
         simp only [h1, bind, Except.bind] at h
         rw [← binary_separator h1]
         split at h
         · unfold verifyTop at h; aesop (config := { terminal := true })
         · cases h; rfl)

/-- Counting an opcode keeps the last separator. -/
theorem countOpcode_separator {ctx : Context} {opcode : UInt8} {s s' : ExecState}
    (h : countOpcode ctx opcode s = .ok s') : s'.codeSeparator = s.codeSeparator := by
  unfold countOpcode at h; aesop

/-- After a loop iteration the last separator is the old one, or it is at the end
of this opcode. -/
theorem dispatch_separator {ctx : Context} {token : Token} {nextByte : Nat} {s s' : ExecState}
    (h : dispatch ctx token nextByte s = .ok s') : s'.codeSeparator = s.codeSeparator ∨
      s'.codeSeparator.elim 0 (·.byteAfter) = nextByte := by
  unfold dispatch at h
  split at h
  · cases h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i s1 hs1
  rw [← countOpcode_separator hs1]
  split at h
  · cases h
  split at h
  · by_cases sep : Opcode.ofByte token.opcode = .codeSeparator
    · rw [sep] at h
      cases h
      exact .inr rfl
    · exact .inl (execute_separator h sep)
  · split at h
    · exact .inl (conditional_separator h)
    · cases h; exact .inl rfl

end BtcLean.Script.Interpreter
