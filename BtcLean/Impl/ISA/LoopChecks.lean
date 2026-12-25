import BtcLean.Impl.ISA.LoopBody
import BtcLean.Impl.ISA.LoopCond
import BtcLean.Impl.ISA.LoopCounted

/-!
  # The checks of btcd's executeOpcode

  executeOpcode rejects some opcodes before the dispatcher sees them. The proofs
  for both processors need the facts of this module about the state of the loop
  and about the Script rule.

  Checked claims:
  * The state of the loop gives an open frame for a function that builds an
    error, before and after the opcode is counted.
  * The rule rejects OP_VERIF and OP_VERNOTIF in every branch.
  * The word for the innermost conditional is one if and only if the branch runs.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Handler (Body Ground Stage ground home)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError)

variable {j : Job} {v : Visit} {m mid : Memory} {st : ExecState} {d size args : Nat}
  {rs : List (Word × Nat)} {c : Bool} {outer : List Bool}

/-- The state of the loop gives the facts about the main stack. -/
theorem Holds.stage (h : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room st m)
    (f : GoFrame j.p j.H v.a v.g v.I m m) : Stage (ground j v m) v.a m := by
  have e := h.engine
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :
      GoOwned j.p j.H v.a v.I r.1 r.2 m := h.owned r (List.mem_of_getElem? eq)
  refine ⟨f, ⟨e.lined.1, e.lined.2.1⟩, e.read, ⟨?_, ?_⟩, ⟨e.main.1, e.main.2, e.lax.1⟩,
    own 1 (r := (j.pl.vm + 296, 8)) rfl, own 5 (r := (j.pl.main, 24 * 1003)) rfl, ?_⟩
  · exact e.fixed (j.pl.vm + 288, 8) (by simp [fixedWords])
  · exact e.fixed (j.pl.vm + 304, 24) (by simp [fixedWords])
  exact Apart.reads (n := 8) (List.pairwise_iff_getElem.mp h.apart 1 5
    (by simp [cells, openWords]) (by simp [cells, openWords]) (by decide))

/-- The open frame of a function, before its first store. The word at its base
is known. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Stage.body (h : Stage (ground j v m) v.a m)
    (deep : size + d ≤ v.a.depth) (even : size % 8 = 0) (top : v.a.top = 48)
    (only : ∀ r ∈ rs, r ∈ home (ground j v m)) :
    Body (ground j v m) (v.a.sp - word size) d size args rs m 0
      [(0, readLE m (v.a.sp - word size) 8)] m := by
  have c := h.callee (k := size) (d := d) (top := size + 48) deep (by omega) even
  refine ⟨c, fun r mem => ?_, .refl, only⟩
  obtain rfl := List.mem_singleton.mp mem
  exact congrArg (readLE m · 8) (BitVec.add_zero _)

/-- The facts about the main stack do not depend on the memory at the start. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Stage.rebase (h : Stage (ground j v m) v.a m)
    (f : GoFrame j.p j.H v.a v.g v.I mid mid) (same : ∀ x, v.I x → mid x = m x)
    (grown : j.H.Grown cost m mid) : Stage (ground j v mid) v.a mid := by
  have keep {b : Word} {n k o : Nat} (s : Span v.I b n) (fits : o + k ≤ n) :
      readLE mid (b + word o) k = readLE m (b + word o) k :=
    Taproot.read_kept same (s.field o k fits)
  obtain ⟨one, two⟩ : Span v.I (j.pl.vm + 288) 8 ∧ Span v.I (j.pl.vm + 304) 24 := h.fixed
  obtain ⟨main, cap, lax⟩ := h.header
  refine ⟨f, h.lined, h.read, h.fixed, ⟨?_, ?_, ?_⟩, h.depth.after grown, h.rows.after grown,
    h.apart⟩
  · have := keep (o := 0) (k := 8) one (by decide)
    rw [show j.pl.vm + 288 + word 0 = j.pl.vm + 288 from BitVec.add_zero _] at this
    exact this.trans main
  · have := keep (o := 0) (k := 8) two (by decide)
    rw [show j.pl.vm + 304 + word 0 = j.pl.vm + 304 from BitVec.add_zero _] at this
    exact this.trans cap
  · have := keep (o := 8) (k := 1) two (by decide)
    rw [show j.pl.vm + 304 + word 8 = j.pl.vm + 312 from BitVec.add_assoc _ _ _] at this
    exact this.trans lax

/-- The same after the opcode is counted, also if the number is too large. -/
theorem Fetched.stage (h : Fetched j v m) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m
        (countStore j v m) ∧
      (∀ x, v.I x → countStore j v m x = m x) ∧
      GoFrame j.p j.H v.a v.g v.I (countStore j v m) (countStore j v m) ∧
      Stage (ground j v (countStore j v m)) v.a (countStore j v m) := by
  obtain ⟨spent, calm, _, _⟩ := h.holds.touched h.frame h.area.2.ge [4]
    (fun r mem => ⟨4, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (countStore_changes (j := j) (v := v))
  have f := (spent.frame h.frame (h.holds.spare h.frame h.area.2.ge)).rebase
  exact ⟨spent, fun x mem => (calm.1 x mem).2, f,
    (h.holds.stage h.frame).rebase f (fun x mem => (calm.1 x mem).2) spent.grown⟩

/-- OP_VERIF and OP_VERNOTIF fail in every branch. -/
theorem fetch_verif {ctx : Context} (few : v.st.opCount ≤ 201) (op : v.op = 101 ∨ v.op = 102) :
    ∃ e, fetchRule ctx v = .error e := by
  by_cases many : 201 < countWith ctx v.op v.st.opCount
  · exact fetch_many few many
  by_cases long : 520 < v.data.bytes.length
  · exact fetch_long long
  have kind : Opcode.ofByte v.op = .verIf := by rcases op with op | op <;> rw [op] <;> decide
  refine ⟨.badOpcode, ?_⟩
  rw [fetch_run (Nat.not_lt.mp many) (Nat.not_lt.mp long) (by rw [kind]; rfl)
    (.inr (by rw [kind]; rfl)), opcodeRule, kind]
  exact ite_self _

/-- The word of a conditional is one if and only if the whole branch runs. -/
theorem condWord_runs : condWord c outer = 1 ↔ (c :: outer).all id = true := by
  rw [condWord, List.all_cons]
  cases outer.all id <;> cases c <;> decide

/-- The slice of the open conditionals and its last word. -/
theorem Holds.last {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    {ctx : Context} {pl : Place} {conds : Word} {room : Nat}
    (h : Holds p H a I ctx pl conds room st m) (shape : st.conditions = c :: outer) :
    readLE m (pl.vm + 352) 8 = conds ∧
      readLE m (pl.vm + 360) 8 = word (outer.length + 1) ∧
      outer.length + 1 ≤ room ∧ room < 2 ^ 60 ∧
      readLE m (lastCond conds outer) 8 = condWord c outer := by
  have slice := h.record
  obtain ⟨_, few, small, stack⟩ := h.conditions
  rw [shape] at slice few stack
  exact ⟨slice.1, slice.2.1, few, small, stack.1⟩

end BtcLean.Impl.ISA.Loop
