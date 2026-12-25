import BtcLean.Impl.ISA.Spend.Budgeted
import BtcLean.Impl.ISA.Spend.StepBounds
import BtcLean.Impl.ISA.X86.InterpreterAnyOpcode

/-!
  # The loop of EvalScript over any script

  The proof follows the tokens of the script. Each step has the result of
  the reference step if the handler of its opcode has, so the loop has the
  result of the reference run. The handlers are an assumption here: each
  opcode in the script needs a proof of `OpcodeRuns`.

  Checked claims:
  * `loopRuns`: the loop reaches the common exit with the state or the error
    of the reference run. This covers open conditionals, truncated pushes,
    the two limits of 201 opcodes and 1000 elements, and skipped branches.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted step_bounds)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState ScriptError SpendContext Token)
open BtcLean.Script.Interpreter (run run_nil run_cons_of_read run_cons_of_read_none)
open BtcLean.Secp256k1 (Point)

/-- The return value for a reference result. -/
def verdictWord {α : Type} : Except ScriptError α → Word
  | .ok _ => 1
  | .error _ => 0

/-- The status for a reference result. -/
def statusOf {α : Type} : Except ScriptError α → Word
  | .ok _ => 0
  | .error e => (Spend.statusCode e).zeroExtend 64

/-- What follows the loop when it has the result of the reference. The
machine is at the common exit. R14 holds the verdict in its low byte, the
status is stored, and R15 holds the start of the alternative stack. After
success the memory agrees with the final state. -/
def Ended (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) (result : Except ScriptError ExecState) : Prop :=
  ∀ z v s L, AtExit fs E L v → v.regs 15 = L.altOut →
    (v.regs 14).truncate 8 = (verdictWord result).truncate 8 →
    readLE v.mem E.err 4 = statusOf result → (∀ s', result = .ok s' → s = s') →
    Between H S base start (E.at_ z) mine k v.mem s L → Served p lib post v

/-- The numbers of the reference state that the machine keeps in 32 bits,
when the next token starts at the position `pos` of the script. -/
structure Counted (pos : Nat) (s : ExecState) : Prop where
  /-- The opcode count. -/
  count : s.opCount ≤ 201
  /-- Each open conditional had its own opcode. -/
  open_ : s.conditions.length ≤ s.opcodePosition
  /-- Each opcode had at least one byte. -/
  position : s.opcodePosition ≤ pos
  /-- The elements on both stacks. -/
  few : s.stack.length + s.altStack.length ≤ 1000

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {j k pos : Nat} {s : ExecState} {post : State → Prop}
  {result : Except ScriptError ExecState} {e : ScriptError}

/-- The facts about the call do not depend on the position of the reader. -/
theorem EvalAround.at_
    (h : EvalAround p H lib S base start fs E table tx cache ctx c encode pair) (z : Word) :
    EvalAround p H lib S base start fs (E.at_ z) table tx cache ctx c encode pair :=
  ⟨h.services, h.fixed.at_ z, h.spend.at_ z, h.code, h.checker⟩

/-- Neither does the place of the execution data. -/
theorem EvalExec.at_ (h : EvalExec S E) (z : Word) : EvalExec S (E.at_ z) :=
  ⟨h.inside, h.apart, h.vec, h.listed⟩

/-- Nor does the common exit. -/
theorem AtExit.at_ {L : Layout} {v : State} (h : AtExit fs E L v) (z : Word) :
    AtExit fs (E.at_ z) L v :=
  h.imp (fun h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2⟩)
    fun h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2⟩

/-- Nor does what follows the loop. -/
theorem Ended.at_ (h : Ended p H lib post S base start fs E mine k result) (z : Word) :
    Ended p H lib post S base start fs (E.at_ z) mine k result :=
  fun z' v s L exit => h z' v s L (AtExit.at_ (E := E.at_ z) exit E.cursor)

/-- An error in a step ends the loop. -/
private theorem Ended.failed (h : Ended p H lib post S base start fs E mine k (.error e)) :
    Handled p H lib post S base start fs E mine k (.error e) :=
  fun v s L exit r15 r14 status between =>
    h E.cursor v s L exit r15 r14
      (status.trans (BitVec.ofNat_toNat ..)) (fun _ eq => by cases eq) between

/-- The end of the loop when the script is used up. -/
private theorem finished (fixed : EvalFixed p H lib S base start fs E)
    (small : s.conditions.length ≤ 10000)
    (next : Ended p H lib post S base start fs E mine k (run c [] s)) :
    ∀ v L, EvalSite fs E (evalEntry + 750) v →
      v.regs 13 = L.altOut + word (24 * L.altRows.length) → v.regs 15 = L.altOut →
      Between H S base start E mine k v.mem s L → Served p lib post v := by
  intro v L site r13 r15 h
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE v.mem (E.sp + o) i = w := h.stage.cells _ mem
  have depth := cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])
  have one := cell 66#64 1 1 (by simp [EvalCall.cells])
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have length : (E.during s L).depth = word s.conditions.length := rfl
  rw [length] at depth
  rw [run_nil] at next
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  cases conditions : s.conditions with
  | nil =>
    rw [conditions] at next depth
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, s13, s15, s14, same⟩ :=
      scriptDone (f := f) (fs := fsV) linked room top frame depth one errAt alt altEnd
        fixed.errSome write
    refine .code path (next E.cursor t s L (.inl ⟨⟨pcT, topT, frameT, scriptT.trans script,
      tlsT, path.direction.trans df⟩, s13⟩) s15 (by rw [s14]; rfl) ?_ (fun _ eq => by cases eq; rfl)
      (same.symm ▸ h.status fixed storeLE_changes))
    rw [same]
    change readLE (storeLE 4 m E.err 0) E.err 4 = 0
    rw [StackReads.four]
    decide
  | cons b rest =>
    rw [conditions] at next
    have deep : (word s.conditions.length).truncate 32 ≠ 0#32 := by
      intro zero
      have value : (word s.conditions.length).toNat = s.conditions.length :=
        Counts.value (by omega)
      have := congrArg BitVec.toNat zero
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, value,
        Nat.mod_eq_of_lt (by omega)] at this
      rw [conditions] at this
      cases this
    obtain ⟨-, t, path, failed⟩ := scriptOpen (f := f) (fs := fsV) linked room top frame r13 r15
      depth deep errAt fixed.errSome write
    exact .code path (Between.failed (j := 0) fixed h next.failed (script ▸ failed)
      (path.direction.trans df))

/-- The loop agrees with the reference on every script whose opcodes have a
proof, unless the reference stops at a number that is too long. -/
theorem loopRuns {P : UInt8 → Prop} {cost : UInt8 → Nat} {rest : List UInt8}
    (runs : ∀ op, P op → OpcodeRuns (cost op) op) (covered : Budgeted P cost k rest) :
    ∀ (E : EvalCall) (pos : Nat) (s : ExecState),
      EvalAround p H lib S base start fs E table tx cache ctx c encode pair → EvalExec S E →
      E.code.drop pos = rest → pos ≤ E.code.length → E.cursor = E.data + word pos →
      Counted pos s → run c rest s ≠ .error .invalidNumber →
      Ended p H lib post S base start fs E mine j (run c rest s) →
      (rest ≠ [] → ∀ v L, EvalSite fs E (evalEntry + 490) v →
        Between H S base start E mine (j + k) v.mem s L → Served p lib post v) ∧
      Stepped p H lib post S base start fs E mine (j + k) pos (.ok s) := by
  induction covered using Budgeted.rule with
  | @done k =>
    intro E pos s around exec drop inside cursor counted numbers next
    have all : pos = E.code.length := by
      have := congrArg List.length drop
      rw [List.length_drop, List.length_nil] at this
      omega
    refine ⟨fun some => absurd rfl some, fun v L site r13 r15 h => ?_⟩
    rw [ite_eq_right (by omega)] at site
    have := counted.open_
    have := counted.position
    have := around.fixed.small
    exact finished around.fixed (by omega) next v L site r13 r15 h.fewer
  | @broken k op tail read =>
    intro E pos s around exec drop inside cursor counted numbers next
    have size := congrArg List.length drop
    rw [List.length_drop, List.length_cons] at size
    rw [run_cons_of_read_none s read] at next
    suffices top : ∀ v L, EvalSite fs E (evalEntry + 490) v →
        Between H S base start E mine (j + (k + 1)) v.mem s L → Served p lib post v from
      ⟨fun _ => top, fun v L site _ _ h => top v L (by rwa [ite_eq_left (by omega)] at site) h⟩
    intro v L site h
    refine Between.token (k := j + k) around.fixed h site cursor inside
      fun u new cap z site1 found h1 => ?_
    rw [drop] at found
    simp only [ReadResult, Scan.read, read] at found
    have fixed := around.fixed
    have linked := fixed.linked.work fixed.ses h1.stage.work
    have room := fixed.frame.room fixed.ses (by decide)
    have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ ((E.at_ z).during s
        (L.main new cap (Output.payload (E.code.drop pos)) L.out L.cap L.rows)).cells) :
        readLE u.mem (E.sp + o) 8 = w := h1.stage.cells _ mem
    have errAt := cell 152#64 E.err (by simp [EvalCall.cells, EvalCall.during, EvalCall.at_])
    have alt := cell 320#64 L.altOut (by simp [EvalCall.cells, EvalCall.during, Layout.main])
    have altEnd := cell 328#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during, Layout.main])
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site1
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, failed⟩ := tokenFailed (f := f) (fs := fsV) linked room top frame found.1
      errAt alt altEnd fixed.errSome (err_write fixed)
    exact .code path (Between.failed (fixed.at_ z) h1 (next.at_ z).failed (script ▸ failed)
      (path.direction.trans df))
  | @token k op tail after t read known _ ih =>
    intro E pos s around exec drop inside cursor counted numbers next
    have size := congrArg List.length drop
    rw [List.length_drop, List.length_cons] at size
    obtain ⟨rfl, -, afterEq, sizes⟩ := Token.read_consumes read
    rw [List.length_cons] at sizes
    have positive := Token.read_progress read
    rw [List.length_cons] at positive
    have at_ : c.script.length - after.length = pos + t.byteSize := by
      rw [← around.code]
      omega
    rw [run_cons_of_read s read, at_] at next numbers
    suffices top : ∀ v L, EvalSite fs E (evalEntry + 490) v →
        Between H S base start E mine (j + (k + cost t.opcode + 1)) v.mem s L →
        Served p lib post v from
      ⟨fun _ => top, fun v L site _ _ h => top v L (by rwa [ite_eq_left (by omega)] at site) h⟩
    intro v L site h
    refine Between.token (k := j + k + cost t.opcode) around.fixed
      (by rw [show j + k + cost t.opcode + 1 = j + (k + cost t.opcode + 1) by omega]; exact h)
      site cursor inside fun u new cap z site1 found h1 => ?_
    rw [drop] at found
    simp only [ReadResult, Scan.read, read] at found
    obtain ⟨value, opcode, moved⟩ := found
    rw [BitVec.add_assoc, Counts.add] at moved
    have payload : Output.payload (E.code.drop pos) = t.data := by
      simp only [drop, Output.payload, Scan.read, read]
    refine anyOpcode (E := E.at_ z) (next := pos + t.byteSize) (around.at_ z) (exec.at_ z) h1
      payload moved (by change _ ≤ E.code.length; omega)
      (by have := counted.position; omega) counted.open_ counted.few counted.count
      ⟨site1.1, site1.2, site1.3, site1.4, site1.5, site1.6⟩ value opcode (runs _ known)
      (fun bad => numbers (by rw [bad])) ?_
    have old : c.sigVersion.isPreTapscript = true := by
      rcases around.spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
    cases stepped : Script.Interpreter.step c t (pos + t.byteSize) s with
    | error e =>
      simp only [stepped] at next
      intro v s' L' exit r15 r14 status between
      exact (next.at_ z).failed v s' L' exit r15 r14 status between.fewer
    | ok s1 =>
      simp only [stepped] at next numbers
      obtain ⟨b1, b2, b3, b4⟩ := step_bounds old counted.count stepped
      have := counted.open_
      have := counted.position
      exact (ih (E.at_ z) (pos + t.byteSize) s1 (around.at_ z) (exec.at_ z)
        (by change E.code.drop _ = _; rw [← List.drop_drop, drop, ← afterEq])
        (by change _ ≤ E.code.length; omega) moved
        ⟨b1, by omega, by omega, b4⟩ numbers (next.at_ z)).2

end BtcLean.Impl.ISA.X86.Interpreter
