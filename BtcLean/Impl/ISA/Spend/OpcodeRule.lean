import BtcLean.Script.Interpreter.OpcodePosition
import BtcLean.Script.Interpreter.Properties

/-!
  # One interpreter step in the order of the machine code

  The loop of EvalScript treats every opcode in the same way before it jumps
  to a handler: it checks the size of the push, counts the opcode, rejects a
  disabled opcode and skips an opcode in a branch that is not executed. After
  the handler it checks the size of the stacks. This module splits the
  reference step into these parts, so that a proof about one opcode is only
  about its handler. Nothing here depends on the processor.

  Checked claims:
  * `step_any`: the reference step is the common checks, then `handle`, then
    the check of the stack size. `step_eq` is the case before Tapscript.
  * `handle_only`: most handlers change only the main stack and the opcode
    count. `handle_plain` is the case before Tapscript.
  * `handle_position`: no handler changes the opcode position.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- The opcode count after an opcode. -/
def countAfter (op : UInt8) (count : Nat) : Nat := if 0x60 < op.toNat then count + 1 else count

/-- The opcode count after an opcode under the rules of the context `c`.
Tapscript counts no opcode. -/
def countIn (c : Context) (op : UInt8) (count : Nat) : Nat :=
  if c.sigVersion.isPreTapscript then countAfter op count else count

/-- The loop jumps to the handler of an opcode if the current branch is
executed, or if the opcode is conditional. -/
def Reached (op : UInt8) (s : ExecState) : Prop :=
  s.conditions.all id = true ∨ (Opcode.ofByte op).isConditional = true

/-- The effect of the handler. `data` is the payload and `next` the position
after the token. The state already contains the new opcode count. -/
def handle (c : Context) (op : UInt8) (data : List UInt8) (next : Nat) (s : ExecState) :
    Except ScriptError ExecState :=
  if s.conditions.all id then execute c data next (Opcode.ofByte op) s
  else conditional c (Opcode.ofByte op) false s

/-- The position in the script after the last OP_CODESEPARATOR. -/
def separatorByte (s : ExecState) : Nat := (s.codeSeparator.map (·.byteAfter)).getD 0

variable {c : Context} {t : Token} {n : Nat} {s : ExecState} {op : UInt8} {data : List UInt8}

/-- Before Tapscript the count goes up. -/
theorem countIn_old (old : c.sigVersion.isPreTapscript = true) (count : Nat) :
    countIn c op count = countAfter op count := ite_eq_left old

/-- Tapscript keeps the count. -/
theorem countIn_tap (tap : c.sigVersion = .tapscript) (count : Nat) :
    countIn c op count = count := by
  rw [countIn, tap]
  rfl

/-- The count is checked and then stored. -/
private theorem count_eq (counted : s.opCount ≤ 201) :
    countOpcode c op s = if 201 < countIn c op s.opCount then .error .opCount
      else .ok { s with opCount := countIn c op s.opCount } := by
  unfold countOpcode countIn countAfter
  cases c.sigVersion.isPreTapscript
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, not_lt.mpr counted]
  rw [Bool.true_and]
  by_cases big : 0x60 < op.toNat
  · simp only [big, decide_true, ↓reduceIte]
  · simp only [big, decide_false, Bool.false_eq_true, ↓reduceIte, not_lt.mpr counted]

open Classical in
/-- One step of the reference. -/
theorem step_any (counted : s.opCount ≤ 201) :
    step c t n s =
      if 520 < t.data.length then .error .pushSize
      else if 201 < countIn c t.opcode s.opCount then .error .opCount
      else if (Opcode.ofByte t.opcode).isDisabled = true then .error .disabledOpcode
      else if Reached t.opcode s then
        (handle c t.opcode t.data n { s with opCount := countIn c t.opcode s.opCount }).bind
          checkStackSize
      else checkStackSize { s with opCount := countIn c t.opcode s.opCount } := by
  unfold step dispatch
  rw [count_eq counted]
  by_cases long : 520 < t.data.length
  · simp only [long, ↓reduceIte]
    rfl
  by_cases many : 201 < countIn c t.opcode s.opCount
  · simp only [long, many, ↓reduceIte]
    rfl
  simp only [long, many, ↓reduceIte]
  change (if (Opcode.ofByte t.opcode).isDisabled = true then Except.error ScriptError.disabledOpcode
    else if s.conditions.all id = true then _ else if _ then _ else _) >>= checkStackSize = _
  unfold Reached handle
  by_cases off : (Opcode.ofByte t.opcode).isDisabled = true
  · simp only [off, ↓reduceIte]
    rfl
  by_cases live : s.conditions.all id = true
  · simp only [off, live, ↓reduceIte, true_or, Bool.false_eq_true]
    rfl
  by_cases cond : (Opcode.ofByte t.opcode).isConditional = true
  · simp only [off, live, cond, ↓reduceIte, or_true, Bool.false_eq_true]
    rfl
  · simp only [off, live, cond, ↓reduceIte, or_self, Bool.false_eq_true]
    rfl

open Classical in
/-- One step of the reference before Tapscript. -/
theorem step_eq (old : c.sigVersion.isPreTapscript = true) (counted : s.opCount ≤ 201) :
    step c t n s =
      if 520 < t.data.length then .error .pushSize
      else if 201 < countAfter t.opcode s.opCount then .error .opCount
      else if (Opcode.ofByte t.opcode).isDisabled = true then .error .disabledOpcode
      else if Reached t.opcode s then
        (handle c t.opcode t.data n { s with opCount := countAfter t.opcode s.opCount }).bind
          checkStackSize
      else checkStackSize { s with opCount := countAfter t.opcode s.opCount } := by
  rw [step_any counted, countIn_old old]

/-- A state that differs from `s` in the main stack and the opcode count
only. -/
def OnlyStack (s s' : ExecState) : Prop :=
  s' = { s with stack := s'.stack, opCount := s'.opCount }

/-- The opcodes whose handler touches more than the main stack and the
opcode count. -/
def Special : Opcode → Prop
  | .opIf _ | .verIf | .opElse | .endIf | .toAltStack | .fromAltStack | .codeSeparator => True
  | _ => False

/-- The opcodes that check one signature. In Tapscript they also change the
budget. -/
def Signing : Opcode → Prop
  | .checkSig _ | .checkSigAdd => True
  | _ => False

private theorem unary_only {f : Int → Int} {s' : ExecState} (h : unary f s = .ok s') :
    OnlyStack s s' := by
  unfold unary at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    rfl

private theorem binary_only {f : Int → Int → Int} {s' : ExecState} (h : binary f s = .ok s') :
    OnlyStack s s' := by
  unfold binary at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    rfl
  · cases h

private theorem verify_only {e : ScriptError} {s' : ExecState} (h : verifyTop e s = .ok s') :
    OnlyStack s s' := by
  unfold verifyTop at h
  split at h
  · cases h
  · split at h <;> cases h
    rfl

private theorem check_only {signature key : List UInt8} {bit : Bool} {s' : ExecState}
    (old : c.sigVersion.isPreTapscript = true)
    (h : checkSignature c s signature key = .ok (bit, s')) : s' = s := by
  unfold checkSignature at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    rfl
  · rename_i eq
    rw [eq] at old
    cases old

private theorem multisig_only {verify : Bool} {s' : ExecState}
    (h : checkMultiSig c verify s = .ok s') : OnlyStack s s' := by
  unfold checkMultiSig at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
    rfl
  · cases h
    rfl

private theorem checkSig_only {verify : Bool} {s' : ExecState}
    (old : c.sigVersion.isPreTapscript = true) (h : checkSig c verify s = .ok s') :
    OnlyStack s s' := by
  unfold checkSig at h
  split at h
  · obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
    obtain rfl := check_only old answer
    clear h
    dsimp only at done
    split at done
    · split at done <;> cases done
      rfl
    · cases done
      rfl
  · cases h

/-- The other opcodes. -/
theorem execute_only {s' : ExecState} {o : Opcode} (plain : ¬Special o)
    (unsigned : Signing o → c.sigVersion.isPreTapscript = true)
    (h : execute c data n o s = .ok s') : OnlyStack s s' := by
  cases o
  case numEqual verify =>
    simp only [execute] at h
    obtain ⟨s1, first, h⟩ := bind_eq_ok.mp h
    have one := binary_only first
    split at h
    · have two := verify_only h
      rw [OnlyStack, one] at two
      exact two
    · cases h
      exact one
  case checkSigAdd =>
    have old := unsigned trivial
    simp only [execute, checkSigAdd] at h
    split at h
    · cases h
    · rename_i other
      have : c.sigVersion = .tapscript := not_not.mp other
      rw [this] at old
      cases old
  all_goals
    simp only [execute, checkLockTimeVerify, checkSequenceVerify, applyShuffle, pickOrRoll,
      equal, within, hashTop, Bool.false_eq_true, ↓reduceIte] at h
    first
    | exact absurd trivial plain
    | exact unary_only h
    | exact binary_only h
    | exact verify_only h
    | exact checkSig_only (unsigned trivial) h
    | exact multisig_only h
    | (repeat' first
        | (cases h; done)
        | (cases h; rfl)
        | split at h
        | (obtain ⟨_, -, h⟩ := bind_eq_ok.mp h; try dsimp only at h))

/-- The other opcodes, before Tapscript. -/
theorem execute_plain {s' : ExecState} {o : Opcode} (old : c.sigVersion.isPreTapscript = true)
    (plain : ¬Special o) (h : execute c data n o s = .ok s') : OnlyStack s s' :=
  execute_only plain (fun _ => old) h

/-- A handler for another opcode changes only the main stack and the opcode
count. -/
theorem handle_only {s' : ExecState} (plain : ¬Special (Opcode.ofByte op))
    (unsigned : Signing (Opcode.ofByte op) → c.sigVersion.isPreTapscript = true)
    (live : s.conditions.all id = true) (done : handle c op data n s = .ok s') :
    OnlyStack s s' := by
  rw [handle, ite_eq_left live] at done
  exact execute_only plain unsigned done

/-- The same before Tapscript. -/
theorem handle_plain {s' : ExecState} (old : c.sigVersion.isPreTapscript = true)
    (plain : ¬Special (Opcode.ofByte op)) (live : s.conditions.all id = true)
    (done : handle c op data n s = .ok s') : OnlyStack s s' :=
  handle_only plain (fun _ => old) live done

/-- No handler changes the position. The loop does. -/
theorem handle_position {s' : ExecState} (done : handle c op data n s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold handle at done
  split at done
  · exact execute_pos done
  · exact conditional_pos done

end BtcLean.Impl.ISA.Spend
