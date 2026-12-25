import BtcLean.Impl.ISA.LoopGiven

/-!
  # What btcd's executeOpcode finds

  The loop has read the next opcode with its pushed bytes. Nothing is checked or
  counted yet: a push may be too long, the opcode may be disabled, and the
  branch may be skipped.

  Checked claims:
  * If executeOpcode returns an error for a push of more than 520 bytes, for one
    opcode too many and for a disabled opcode, then it agrees with the Script
    rule.
  * If the branch does not run, then the rule only counts the opcode.
  * Otherwise the rule is the one of the dispatcher for the counted state.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError)

/-- What holds at the entry of executeOpcode. -/
structure Fetched (j : Job) (v : Visit) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. -/
  frame : GoFrame j.p j.H v.a v.g v.I m m
  /-- The size of the area. -/
  area : j.need ≤ v.a.depth ∧ v.a.top = 48
  /-- The memory holds the state of the rule. -/
  holds : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m
  /-- The two stacks are within the limit of the rule. -/
  small : v.st.stack.length + v.st.altStack.length ≤ 1000
  /-- The slice of the pushed bytes. -/
  data : Span (Seen j.p v.I) v.data.ptr v.data.bytes.length ∧
    ∀ i (h : i < v.data.bytes.length), m (v.data.ptr + word i) = v.data.bytes[i].toBitVec
  /-- Its size. -/
  size : v.data.bytes.length ≤ v.data.cap ∧ v.data.cap < 2 ^ 63
  /-- Only a data push has pushed bytes. -/
  plain : v.op = 0 ∨ 78 < v.op.toNat → v.data.bytes = []
  /-- The position after the opcode, as the tokenizer keeps it. -/
  next : readLE m (j.pl.vm + 204) 4 = word v.next ∧ v.next ≤ j.ctx.script.length
  /-- The number of opcodes before this one. -/
  position : readLE m (j.pl.vm + 208) 4 = word v.st.opcodePosition ∧
    v.st.opcodePosition < v.next
  /-- Every opcode opens at most one conditional. -/
  nested : v.st.conditions.length ≤ v.st.opcodePosition
  /-- The script after the last executed OP_CODESEPARATOR parses. -/
  parses : Spend.Parses (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)))
  /-- The script after that OP_CODESEPARATOR contains the running opcode. -/
  running : ∃ t ∈ Script.Token.readAll
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))), t.opcode = v.op
  /-- The rules of the current script. -/
  mode : Mode m j.pl v.op j.ctx.sigVersion
  /-- The other premises of the opcode proofs. -/
  extra : j.extra v.I m
  /-- There is enough heap for one opcode. -/
  enough : j.fee ≤ j.H.room m

/-- The mode depends on two words of the engine only. -/
theorem Mode.kept {pl : Place} {op : UInt8} {version : Script.SigVersion} {m heap : Memory}
    (h : Mode m pl op version) (one : readLE heap (pl.vm + 384) 8 = readLE m (pl.vm + 384) 8)
    (two : readLE heap (pl.vm + 392) 8 = readLE m (pl.vm + 392) 8) :
    Mode heap pl op version := by
  unfold Mode at h ⊢
  rwa [one, two]

/-- The Script rule for the opcode of a visit that is not counted yet. -/
def fetchRule (ctx : Context) (v : Visit) : Except ScriptError ExecState :=
  Script.Interpreter.dispatch ctx ⟨v.op, v.data.bytes⟩ v.next v.st

/-- The opcode counts towards the limit of 201 opcodes. -/
def Counts (ctx : Context) (op : UInt8) : Prop :=
  ctx.sigVersion.isPreTapscript = true ∧ 0x60 < op.toNat

/-- The number of opcodes after this one. -/
def countWith (ctx : Context) (op : UInt8) (n : Nat) : Nat :=
  if ctx.sigVersion.isPreTapscript && 0x60 < op.toNat then n + 1 else n

/-- The state in which the opcode is counted. -/
def countState (ctx : Context) (op : UInt8) (st : ExecState) : ExecState :=
  { st with opCount := countWith ctx op st.opCount }

variable {ctx : Context} {v : Visit}

/-- The count goes up for these opcodes only. -/
theorem countWith_eq {op : UInt8} {n : Nat} : (Counts ctx op → countWith ctx op n = n + 1) ∧
    (¬Counts ctx op → countWith ctx op n = n) := by
  unfold countWith Counts
  cases ctx.sigVersion.isPreTapscript <;> by_cases big : 0x60 < op.toNat <;> simp [big]

/-- The rule of the count. -/
theorem count_rule {op : UInt8} {st : ExecState} (few : st.opCount ≤ 201) :
    Script.Interpreter.countOpcode ctx op st =
      if 201 < countWith ctx op st.opCount then .error .opCount
      else .ok (countState ctx op st) := by
  unfold Script.Interpreter.countOpcode countState countWith
  cases ctx.sigVersion.isPreTapscript <;> by_cases big : 0x60 < op.toNat <;>
    simp [big, Nat.not_lt.mpr few]

/-- A push of more than 520 bytes fails. -/
theorem fetch_long (long : 520 < v.data.bytes.length) : ∃ e, fetchRule ctx v = .error e :=
  ⟨.pushSize, ite_eq_left long⟩

/-- One opcode too many fails. -/
theorem fetch_many (few : v.st.opCount ≤ 201) (many : 201 < countWith ctx v.op v.st.opCount) :
    ∃ e, fetchRule ctx v = .error e := by
  unfold fetchRule Script.Interpreter.dispatch
  by_cases long : 520 < v.data.bytes.length
  · exact ⟨_, ite_eq_left long⟩
  refine ⟨.opCount, ?_⟩
  rw [count_rule few]
  simp only [long, many, ↓reduceIte]
  rfl

/-- A disabled opcode fails, also in a branch that does not run. -/
theorem fetch_disabled (few : v.st.opCount ≤ 201)
    (off : (Opcode.ofByte v.op).isDisabled = true) : ∃ e, fetchRule ctx v = .error e := by
  by_cases many : 201 < countWith ctx v.op v.st.opCount
  · exact fetch_many few many
  unfold fetchRule Script.Interpreter.dispatch
  by_cases long : 520 < v.data.bytes.length
  · exact ⟨_, ite_eq_left long⟩
  refine ⟨.disabledOpcode, ?_⟩
  rw [count_rule few]
  simp only [long, many, ↓reduceIte]
  change (if _ then _ else _) = _
  rw [ite_eq_left off]

/-- After the checks the opcode runs if the branch runs or if the opcode is
conditional. -/
theorem fetch_run (few : countWith ctx v.op v.st.opCount ≤ 201)
    (short : v.data.bytes.length ≤ 520) (on : (Opcode.ofByte v.op).isDisabled = false)
    (reached : v.st.conditions.all id = true ∨ (Opcode.ofByte v.op).isConditional = true) :
    fetchRule ctx v =
      opcodeRule ctx v.op v.data.bytes v.next (countState ctx v.op v.st) := by
  have before : v.st.opCount ≤ 201 := by
    have := @countWith_eq ctx v.op v.st.opCount
    by_cases c : Counts ctx v.op
    · have := this.1 c; omega
    · have := this.2 c; omega
  unfold fetchRule Script.Interpreter.dispatch
  rw [ite_eq_right (Nat.not_lt.mpr short), count_rule before, ite_eq_right (Nat.not_lt.mpr few)]
  change (if (Opcode.ofByte v.op).isDisabled = true then _ else if v.st.conditions.all id = true
    then _ else if _ then _ else _) = if v.st.conditions.all id = true then _ else _
  rw [on, ite_eq_right Bool.false_ne_true]
  by_cases live : v.st.conditions.all id = true
  · simp only [live, ↓reduceIte]
  · simp only [live, reached.resolve_left live, ↓reduceIte]

/-- After the checks any other opcode is skipped. -/
theorem fetch_skip (few : countWith ctx v.op v.st.opCount ≤ 201)
    (short : v.data.bytes.length ≤ 520) (on : (Opcode.ofByte v.op).isDisabled = false)
    (idle : v.st.conditions.all id = false) (other : (Opcode.ofByte v.op).isConditional = false) :
    fetchRule ctx v = .ok (countState ctx v.op v.st) := by
  have before : v.st.opCount ≤ 201 := by
    have := @countWith_eq ctx v.op v.st.opCount
    by_cases c : Counts ctx v.op
    · have := this.1 c; omega
    · have := this.2 c; omega
  unfold fetchRule Script.Interpreter.dispatch
  rw [ite_eq_right (Nat.not_lt.mpr short), count_rule before, ite_eq_right (Nat.not_lt.mpr few)]
  change (if (Opcode.ofByte v.op).isDisabled = true then _ else if v.st.conditions.all id = true
    then _ else if _ then _ else _) = _
  simp only [on, idle, other, Bool.false_eq_true, ↓reduceIte]

end BtcLean.Impl.ISA.Loop
