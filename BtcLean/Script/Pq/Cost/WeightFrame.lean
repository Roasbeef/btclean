import BtcLean.Script.Pq.Properties

/-!
  # The validation weight is a frame for every unpriced opcode

  BIP342 charges its budget in the three signature opcodes and nowhere else.
  The consensus step reads and writes the remaining budget only there, so on
  any other opcode the budget can be replaced before the step or after it
  with the same result. This is what lets a leaf be repriced without
  restating the interpreter (`Reprice`).

  Checked claims:
  * `execute_withWeight`: an opcode other than the signature opcodes
    commutes with replacing the budget.
  * `step_withWeight`: so does a whole consensus step on a token that is not
    an executed signature opcode.
-/

namespace BtcLean.Script.Pq.Cost

open BtcLean.Script.Interpreter

/-- A state with its remaining budget replaced. -/
def withWeight (v : Int) (s : ExecState) : ExecState := { s with validationWeight := v }

/-- Whether an opcode spends validation weight in tapscript. -/
def isSigOp : Opcode → Bool
  | .checkSig _ | .checkSigAdd | .checkMultiSig _ => true
  | _ => false

private theorem unary_withWeight (f : Int → Int) (v : Int) (s : ExecState) :
    unary f (withWeight v s) = (unary f s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, r⟩, _⟩
  · rfl
  · simp only [unary, withWeight, bind, Except.bind]
    cases readNumber a <;> rfl

private theorem binary_withWeight (f : Int → Int → Int) (v : Int) (s : ExecState) :
    binary f (withWeight v s) = (binary f s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, _⟩
  · rfl
  · rfl
  · simp only [binary, withWeight, bind, Except.bind]
    cases readNumber b <;> cases readNumber a <;> rfl

private theorem within_withWeight (v : Int) (s : ExecState) :
    within (withWeight v s) = (within s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, _⟩
  · rfl
  · rfl
  · rfl
  · simp only [within, withWeight, bind, Except.bind]
    cases readNumber a <;> cases readNumber b <;> cases readNumber c <;> rfl

private theorem pickOrRoll_withWeight (roll : Bool) (v : Int) (s : ExecState) :
    pickOrRoll roll (withWeight v s) = (pickOrRoll roll s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, _⟩
  · rfl
  · rfl
  · simp only [pickOrRoll, withWeight, bind, Except.bind]
    cases readNumber a with
    | error e => rfl
    | ok n =>
      simp only
      split
      · rfl
      · cases (b :: r)[n.toNat]? <;> rfl

private theorem verifyTop_withWeight (e : ScriptError) (v : Int) (s : ExecState) :
    verifyTop e (withWeight v s) = (verifyTop e s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, r⟩, _⟩
  · rfl
  · simp only [verifyTop, withWeight]
    cases castToBool a <;> rfl

private theorem equal_withWeight (b : Bool) (v : Int) (s : ExecState) :
    equal b (withWeight v s) = (equal b s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨x, _ | ⟨y, r⟩⟩, _⟩
  · rfl
  · rfl
  · simp only [equal, withWeight]
    by_cases h : y = x <;> cases b <;> simp only [h, ite_true, ite_false] <;> rfl

private theorem hashTop_withWeight (f : List UInt8 → List UInt8) (v : Int) (s : ExecState) :
    hashTop f (withWeight v s) = (hashTop f s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, r⟩, _⟩ <;> rfl

private theorem applyShuffle_withWeight (op : Opcode) (v : Int) (s : ExecState) :
    applyShuffle op (withWeight v s) = (applyShuffle op s).map (withWeight v) := by
  simp only [applyShuffle, withWeight]
  cases shuffle op s.stack <;> rfl

private theorem conditional_withWeight (ctx : Context) (op : Opcode) (b : Bool) (v : Int)
    (s : ExecState) :
    conditional ctx op b (withWeight v s) = (conditional ctx op b s).map (withWeight v) := by
  rcases s with ⟨st, alt, conds, _⟩
  cases op <;> try rfl
  · cases b
    · rfl
    · rcases st with _ | ⟨a, r⟩
      · rfl
      · simp only [conditional, withWeight, ite_true]
        by_cases h : ctx.sigVersion = .tapscript ∧ a ≠ [] ∧ a ≠ [1]
        · simp only [ite_eq_left h]; rfl
        · simp only [ite_eq_right h]; rfl
  · cases conds <;> rfl
  · cases conds <;> rfl

private theorem checkLockTimeVerify_withWeight (ctx : Context) (v : Int) (s : ExecState) :
    checkLockTimeVerify ctx (withWeight v s) =
      (checkLockTimeVerify ctx s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, r⟩, _⟩ <;> simp only [checkLockTimeVerify, withWeight]
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

private theorem checkSequenceVerify_withWeight (ctx : Context) (v : Int) (s : ExecState) :
    checkSequenceVerify ctx (withWeight v s) =
      (checkSequenceVerify ctx s).map (withWeight v) := by
  rcases s with ⟨_ | ⟨a, r⟩, _⟩ <;> simp only [checkSequenceVerify, withWeight]
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl

/-- Every opcode but the signature opcodes ignores the budget: replacing it
before the opcode or after gives the same result. -/
theorem execute_withWeight {ctx : Context} {data : List UInt8} {n : Nat} {op : Opcode}
    (h : isSigOp op = false) (v : Int) (s : ExecState) :
    execute ctx data n op (withWeight v s) =
      (execute ctx data n op s).map (withWeight v) := by
  cases op <;> simp only [isSigOp, Bool.true_eq_false] at h <;> simp only [execute]
  all_goals first
    | rfl
    | exact unary_withWeight _ v s | exact binary_withWeight _ v s | exact within_withWeight v s
    | exact pickOrRoll_withWeight _ v s | exact verifyTop_withWeight _ v s
    | exact equal_withWeight _ v s | exact hashTop_withWeight _ v s
    | exact applyShuffle_withWeight _ v s | exact conditional_withWeight ctx _ _ v s
    | exact checkLockTimeVerify_withWeight ctx v s
    | exact checkSequenceVerify_withWeight ctx v s
    | (cases hs : s.stack <;> simp [withWeight, hs, Except.map, push]; done)
    | (cases hs : s.altStack <;> simp [withWeight, hs, Except.map]; done)
    | (rw [binary_withWeight]
       cases binary (fun a b => boolNumber (a = b)) s with
       | error e => rfl
       | ok s₁ =>
         simp only [Except.map, bind, Except.bind]
         split
         · exact verifyTop_withWeight _ v s₁
         · rfl)

/-- A consensus step on a token that is not an executed signature opcode
commutes with replacing the budget. -/
theorem step_withWeight {ctx : Context} {t : Token} {n : Nat} {s : ExecState} (v : Int)
    (h : s.conditions.all id = true → isSigOp (Opcode.ofByte t.opcode) = false) :
    step ctx t n (withWeight v s) = (step ctx t n s).map (withWeight v) := by
  have hcheck : ∀ r : Except ScriptError ExecState,
      (r.map (withWeight v)) >>= checkStackSize = (r >>= checkStackSize).map (withWeight v) := by
    rintro (e | x)
    · rfl
    · simp only [Except.map, bind, Except.bind, checkStackSize, withWeight]
      split <;> rfl
  have hcount : countOpcode ctx t.opcode (withWeight v s) =
      (countOpcode ctx t.opcode s).map (withWeight v) := by
    unfold countOpcode; simp only [withWeight]
    by_cases h₁ : (ctx.sigVersion.isPreTapscript && decide (0x60 < t.opcode.toNat)) = true
    · by_cases h₂ : 201 < s.opCount + 1
      · simp only [h₁, h₂, ite_true]; rfl
      · simp only [h₁, h₂, ite_true, ite_false]; rfl
    · simp only [h₁]; rfl
  have hcond : ∀ s₁, countOpcode ctx t.opcode s = .ok s₁ → s₁.conditions = s.conditions := by
    intro s₁ hs; unfold countOpcode at hs
    repeat' split at hs
    all_goals cases hs
    all_goals rfl
  unfold step
  rw [← hcheck]
  congr 1
  unfold dispatch
  split
  · rfl
  · rw [hcount]
    cases hc : countOpcode ctx t.opcode s with
    | error e => rfl
    | ok s₁ =>
      simp only [Except.map, bind, Except.bind]
      split
      · rfl
      · have hs₁ := hcond s₁ hc
        by_cases hx : s₁.conditions.all id = true
        · have := execute_withWeight (ctx := ctx) (data := t.data) (n := n) (h (hs₁ ▸ hx)) v s₁
          simp only [withWeight, hx, ite_true] at this ⊢
          exact this
        · have := conditional_withWeight ctx (Opcode.ofByte t.opcode) false v s₁
          simp only [withWeight, hx] at this ⊢
          split
          · simp at *
          · split
            · exact this
            · rfl

end BtcLean.Script.Pq.Cost
