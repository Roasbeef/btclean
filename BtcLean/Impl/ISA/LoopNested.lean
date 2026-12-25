import BtcLean.Script.Interpreter.OpcodePosition

/-!
  # Every opcode opens at most one conditional

  Checked claims:
  * An opcode adds at most one entry to the list of open conditionals.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter

variable {ctx : Context} {s t : ExecState}

private theorem unary_same {f : Int → Int} (h : unary f s = .ok t) :
    t.conditions = s.conditions := by
  unfold unary at h; aesop (add norm simp [bind, Except.bind])

private theorem binary_same {f : Int → Int → Int} (h : binary f s = .ok t) :
    t.conditions = s.conditions := by
  unfold binary at h; aesop (add norm simp [bind, Except.bind])

private theorem within_same (h : within s = .ok t) : t.conditions = s.conditions := by
  unfold within at h; aesop (add norm simp [bind, Except.bind])

private theorem pick_same {roll : Bool} (h : pickOrRoll roll s = .ok t) :
    t.conditions = s.conditions := by
  unfold pickOrRoll at h; aesop (add norm simp [bind, Except.bind])

private theorem multisig_same {verify : Bool} (h : checkMultiSig ctx verify s = .ok t) :
    t.conditions = s.conditions := by
  unfold checkMultiSig at h; aesop (add norm simp [bind, Except.bind])

private theorem signature_same {sig key : List UInt8} {r : Bool × ExecState}
    (h : checkSignature ctx s sig key = .ok r) : r.2.conditions = s.conditions := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

private theorem checkSig_same {verify : Bool} (h : checkSig ctx verify s = .ok t) :
    t.conditions = s.conditions := by
  unfold checkSig at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      have := signature_same hr
      aesop
  · cases h

private theorem checkAdd_same (h : checkSigAdd ctx s = .ok t) : t.conditions = s.conditions := by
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
          have := signature_same hr
          aesop
    · cases h

private theorem conditional_one {op : Opcode} {runs : Bool}
    (h : conditional ctx op runs s = .ok t) : t.conditions.length ≤ s.conditions.length + 1 := by
  unfold conditional at h
  aesop (add safe (by omega))

private theorem lock_same (h : checkLockTimeVerify ctx s = .ok t) :
    t.conditions = s.conditions := by
  unfold checkLockTimeVerify at h; aesop

private theorem sequence_same (h : checkSequenceVerify ctx s = .ok t) :
    t.conditions = s.conditions := by
  unfold checkSequenceVerify at h; aesop

private theorem execute_one {data : List UInt8} {next : Nat} {op : Opcode}
    (h : execute ctx data next op s = .ok t) :
    t.conditions.length ≤ s.conditions.length + 1 := by
  have same (eq : t.conditions = s.conditions) :
      t.conditions.length ≤ s.conditions.length + 1 := by rw [eq]; exact Nat.le_succ _
  cases op <;> simp only [execute] at h <;>
    first
    | exact conditional_one h
    | (refine same ?_; first
      | (cases h; rfl)
      | exact unary_same h | exact binary_same h | exact within_same h | exact pick_same h
      | exact checkSig_same h | exact checkAdd_same h | exact multisig_same h
      | exact lock_same h | exact sequence_same h
      | (unfold verifyTop at h; aesop (config := { terminal := true }))
      | (unfold equal at h; aesop (config := { terminal := true }))
      | (unfold hashTop at h; aesop (config := { terminal := true }))
      | (unfold applyShuffle at h; aesop (config := { terminal := true }))
      | aesop (config := { terminal := true })
      | (cases one : binary (fun a b => boolNumber (a = b)) s with
         | error e => simp [one, bind, Except.bind] at h
         | ok u =>
           simp only [one, bind, Except.bind] at h
           rw [← binary_same one]
           split at h
           · unfold verifyTop at h; aesop (config := { terminal := true })
           · cases h; rfl))

/-- An opcode adds at most one open conditional. -/
theorem dispatch_one {token : Token} {next : Nat} (h : dispatch ctx token next s = .ok t) :
    t.conditions.length ≤ s.conditions.length + 1 := by
  unfold dispatch at h
  split at h
  · cases h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i u first
  have same : u.conditions = s.conditions := by
    unfold countOpcode at first
    aesop
  rw [← same]
  split at h
  · cases h
  split at h
  · exact execute_one h
  · split at h
    · exact conditional_one h
    · cases h
      exact Nat.le_succ _

end BtcLean.Impl.ISA.Loop
