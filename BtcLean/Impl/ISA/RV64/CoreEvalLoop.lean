import BtcLean.Impl.ISA.RV64.CoreEvalAnyOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalAtExit
import BtcLean.Impl.ISA.RV64.CoreEvalDone
import BtcLean.Impl.ISA.Spend.Budgeted
import BtcLean.Impl.ISA.Spend.Counted
import BtcLean.Impl.ISA.Spend.StepBounds

/-!
  # The loop of EvalScript over any script on RV64

  The proof follows the tokens of the script. Each step has the result of
  the reference step if the handler of its opcode has, so the loop has the
  result of the reference run. The handlers are an assumption here: each
  opcode in the script needs a proof of `OpcodeRuns`.

  Checked claims:
  * `loopRuns`: the loop reaches the common exit with the state or the error
    of the reference run. This covers open conditionals, truncated pushes,
    the two limits of 201 opcodes and 1000 elements, and skipped branches.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Budgeted Counted step_bounds)
open BtcLean.Script (Context ExecState ScriptError SpendContext Token)
open BtcLean.Script.Interpreter (run run_nil run_cons_of_read run_cons_of_read_none)
open BtcLean.Secp256k1 (Point)
open CoreSpend

/-- What follows the loop when it has the result of the reference. The
machine is at the common exit. X8 holds the verdict and the status is
stored. After success the memory agrees with the final state. -/
def Ended (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) (result : Except ScriptError ExecState) : Prop :=
  ∀ z v s L, AtExit E L v → v.regs 8 = verdictWord result →
    readLE v.mem E.err 4 = statusOf result → (∀ s', result = .ok s' → s = s') →
    Between H S base start (E.at_ z) mine k v.mem s L → Served p lib post v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {j k pos : Nat} {s : ExecState} {post : State → Prop}
  {result : Except ScriptError ExecState} {e : ScriptError}

/-- The facts about the call do not depend on the position of the reader. -/
theorem EvalAround.at_
    (h : EvalAround p H lib S base start cell E table tx cache ctx c encode pair) (z : Word) :
    EvalAround p H lib S base start cell (E.at_ z) table tx cache ctx c encode pair :=
  ⟨h.services, h.fixed.at_ z, h.spend.at_ z, h.code, h.checker⟩

/-- Neither does the place of the execution data. -/
theorem EvalExec.at_ (h : EvalExec S E) (z : Word) : EvalExec S (E.at_ z) :=
  { h with }

/-- Nor does what follows the loop. -/
theorem Ended.at_ (h : Ended p H lib post S base start E mine k result) (z : Word) :
    Ended p H lib post S base start (E.at_ z) mine k result :=
  fun z' v s L exit => h z' v s L (AtExit.at_ (E := E.at_ z) exit E.cursor)

/-- An error in a step ends the loop. -/
private theorem Ended.failed (h : Ended p H lib post S base start E mine k (.error e)) :
    Handled p H lib post S base start E mine k (.error e) :=
  fun v r s L hold exit status between =>
    h E.cursor v s L ⟨exit.1, (exit.2.1 2 (by simp)).trans hold.all.1,
      (exit.2.1 3 (by simp)).trans hold.all.2.1, (exit.2.1 4 (by simp)).trans hold.all.2.2.1,
      exit.2.2.1, exit.2.2.2.1⟩ exit.2.2.2.2
      (status.trans (BitVec.ofNat_toNat ..)) (fun _ eq => by cases eq) between

/-- The end of the loop when the script is used up. -/
private theorem finished (fixed : EvalFixed p H lib S base start cell E)
    (small : s.conditions.length ≤ 10000)
    (next : Ended p H lib post S base start E mine k (run c [] s)) :
    ∀ v L, EvalSite (E.during s L) (evalEntry + 516) v →
      v.regs 25 = L.altOut + word (24 * L.altRows.length) → v.regs 26 = L.altOut →
      Between H S base start E mine k v.mem s L → Served p lib post v := by
  intro v L site r25 r26 h
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have write := err_write fixed
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE v.mem (E.sp + o) i = w := h.stage.cells _ mem
  have depth := cell 96#64 8 (E.during s L).depth (by simp [EvalCall.cells])
  have alt := cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have length : (E.during s L).depth = word s.conditions.length := rfl
  rw [length] at depth
  rw [run_nil] at next
  have regs := site.hold.all
  obtain ⟨pc, r, m⟩ := v
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  cases conditions : s.conditions with
  | nil =>
    rw [conditions] at next depth
    obtain ⟨t, path, pcT, kept, s25, s26, s8, same⟩ := scriptDone linked room regs.1 depth
      regs.2.2.2.2.2.1 alt altEnd fixed.errSome write
    refine .code path (next E.cursor t s L ⟨.inl pcT, (kept 2 (by simp)).trans regs.1,
      (kept 3 (by simp)).trans regs.2.1, (kept 4 (by simp)).trans regs.2.2.1, s25, s26⟩ s8 ?_
      (fun _ eq => by cases eq; rfl) (same.symm ▸ h.status fixed storeLE_changes))
    rw [same]
    change readLE (storeLE 4 m E.err 0) E.err 4 = 0
    rw [X86.StackReads.four]
    decide
  | cons b rest =>
    rw [conditions] at next
    obtain ⟨t, path, failed⟩ := scriptOpen linked room regs.1 r25 r26 depth
      (by rw [conditions]; exact Nat.zero_lt_succ _) (by omega) regs.2.2.2.2.2.1 fixed.errSome write
    exact .code path (Between.failed (j := 0) fixed h next.failed hold failed)

/-- The loop agrees with the reference on every script whose opcodes have a
proof, unless the reference stops at a number that is too long. -/
theorem loopRuns {P : UInt8 → Prop} {cost : UInt8 → Nat} {rest : List UInt8}
    (runs : ∀ op, P op → OpcodeRuns (cost op) op) (covered : Budgeted P cost k rest) :
    ∀ (E : EvalCall) (pos : Nat) (s : ExecState),
      EvalAround p H lib S base start cell E table tx cache ctx c encode pair → EvalExec S E →
      E.code.drop pos = rest → pos ≤ E.code.length → E.cursor = E.data + word pos →
      Counted pos s → run c rest s ≠ .error .invalidNumber →
      Ended p H lib post S base start E mine j (run c rest s) →
      (rest ≠ [] → ∀ v L, EvalSite (E.during s L) (evalEntry + 372) v →
        Between H S base start E mine (j + k) v.mem s L → Served p lib post v) ∧
      Stepped p H lib post S base start E mine (j + k) pos (.ok s) := by
  induction covered using Budgeted.rule with
  | @done k =>
    intro E pos s around exec drop inside cursor counted numbers next
    have all : pos = E.code.length := by
      have := congrArg List.length drop
      rw [List.length_drop, List.length_nil] at this
      omega
    refine ⟨fun some => absurd rfl some, fun v L site r25 r26 h => ?_⟩
    rw [ite_eq_right (by omega)] at site
    have := counted.open_
    have := counted.position
    have := around.fixed.small
    exact finished around.fixed (by omega) next v L site r25 r26 h.fewer
  | @broken k op tail read =>
    intro E pos s around exec drop inside cursor counted numbers next
    have size := congrArg List.length drop
    rw [List.length_drop, List.length_cons] at size
    rw [run_cons_of_read_none s read] at next
    suffices top : ∀ v L, EvalSite (E.during s L) (evalEntry + 372) v →
        Between H S base start E mine (j + (k + 1)) v.mem s L → Served p lib post v from
      ⟨fun _ => top, fun v L site _ _ h => top v L (by rwa [ite_eq_left (by omega)] at site) h⟩
    intro v L site h
    refine Between.token (k := j + k) around.fixed h site cursor inside
      fun u new cap z site1 found h1 => ?_
    rw [drop] at found
    simp only [ReadResult, Scan.read, read] at found
    have fixed := around.fixed
    have linked := fixed.linked.work fixed.ses h1.stage.work
    have room := fixed.frame.room fixed.ses
    have write : DataAccess p.writable E.err 4 := err_write fixed
    have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ ((E.at_ z).during s
        (L.main new cap (Output.payload (E.code.drop pos)) L.out L.cap L.rows)).cells) :
        readLE u.mem (E.sp + o) 8 = w := h1.stage.cells _ mem
    have alt := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during, Layout.main])
    have altEnd := cell 344#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during, Layout.main])
    have regs := site1.hold.all
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site1
    dsimp only at *
    subst pcE
    obtain ⟨t, path, failed⟩ := tokenFailed linked room regs.1 found.1 regs.2.2.2.2.2.1
      alt altEnd fixed.errSome write
    exact .code path (Between.failed (fixed.at_ z) h1 (next.at_ z).failed hold failed)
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
    suffices top : ∀ v L, EvalSite (E.during s L) (evalEntry + 372) v →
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
    rw [BitVec.add_assoc, X86.Counts.add] at moved
    have payload : Output.payload (E.code.drop pos) = t.data := by
      simp only [drop, Output.payload, Scan.read, read]
    refine anyOpcode (E := E.at_ z) (next := pos + t.byteSize) (around.at_ z) (exec.at_ z) h1
      payload moved (by change _ ≤ E.code.length; omega)
      (by have := counted.position; omega) counted.open_ counted.few counted.count
      site1 value opcode (runs _ known) (fun bad => numbers (by rw [bad])) ?_
    have old : c.sigVersion.isPreTapscript = true := by
      rcases around.spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
    cases stepped : Script.Interpreter.step c t (pos + t.byteSize) s with
    | error e =>
      simp only [stepped] at next
      intro v r s' L' hold failed status between
      exact (next.at_ z).failed v r s' L' hold failed status between.fewer
    | ok s1 =>
      simp only [stepped] at next numbers
      obtain ⟨b1, b2, b3, b4⟩ := step_bounds old counted.count stepped
      have := counted.open_
      have := counted.position
      exact (ih (E.at_ z) (pos + t.byteSize) s1 (around.at_ z) (exec.at_ z)
        (by change E.code.drop _ = _; rw [← List.drop_drop, drop, ← afterEq])
        (by change _ ≤ E.code.length; omega) moved
        ⟨b1, by omega, by omega, b4⟩ numbers (next.at_ z)).2

end BtcLean.Impl.ISA.RV64.CoreEval
