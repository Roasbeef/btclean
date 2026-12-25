import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.X86.LoopJudge
import BtcLean.Impl.ISA.X86.LoopLast
import BtcLean.Impl.ISA.X86.LoopRefused
import BtcLean.Impl.ISA.X86.LoopScripts
import BtcLean.Impl.ISA.X86.LoopSelect

/-!
  # The output script and the redeem script of a P2SH input on x86-64

  The loop starts the output script, and the engine has a copy of the stack. The
  redeem script is any script on the top of this stack.

  Checked claims:
  * The outcome of the loop is the one of the Script rule: the output script
    accepts the stack, and the redeem script accepts the items below it.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context isPayToScriptHash)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

/-- What the loop needs for a P2SH input. The engine has the input script and the
output script. The opcode proofs get `k` bytes of the stack, and the runtime calls
of Step get `d` or `e` bytes. A copy of the stack takes at most `c` from the
heap. -/
structure RedeemNeeds (j : Job) (lib : Library) (d e k fee c : Nat) (S : Scripts) : Prop where
  /-- The ends of the scripts. -/
  turn : TurnNeeds j lib d S
  /-- The P2SH case of Step. -/
  hash : HashNeeds j lib e fee
  /-- The checks of the result. -/
  check : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m
  /-- The opcodes of the first two scripts. -/
  steps : ∀ i < 2, StepNeeds (j.script S i) lib k
  /-- The opcodes of the redeem script. -/
  redeem : ∀ table text cap script, table.toNat % 8 = 0 → script.length ≤ 520 →
    Spend.Parses script → StepNeeds (j.relist table 3 2 text cap script) lib k
  /-- The engine knows that this is a P2SH input. -/
  mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 1
  /-- There are two scripts. -/
  two : j.pl.count = 2
  /-- The output script has the form for P2SH. -/
  lock : isPayToScriptHash (S 1).1 = true
  /-- The stack for the tokenizer and the checks. -/
  deep : 352 + d ≤ j.need
  /-- An error message fits the budget of an opcode. -/
  pay : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee
  /-- So does a copy of the stack. -/
  copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ c

variable {j : Job} {lib : Library} {w : Turn} {link q : Word} {s t u : State} {m heap : Memory}
  {items : List Item} {d e k fee c cost : Nat} {S : Scripts} {good good' : Prop}

/-- The outcome depends only on the truth of the claim. -/
theorem Outcome.congr (h : Outcome j w link good s t) (same : good ↔ good') :
    Outcome j w link good' s t := by
  rwa [← propext same]

/-- The witness program stays the same between two scripts. -/
theorem still_plain (h : Ready (j.under 256) w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) :
    readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 := by
  have := read_part (h.turn_kept spent).2
    (h.holds.engine.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
  change readLE heap (j.pl.vm + 384 + word 8) 8 = readLE m (j.pl.vm + 384 + word 8) 8 at this
  rwa [show j.pl.vm + 384 + word 8 = j.pl.vm + 392 by rw [BitVec.add_assoc]; rfl] at this

/-- The output script accepts the stack if the whole rule does. -/
theorem redeems_first {ctx : Context} {pk : List UInt8} {stack : List (List UInt8)}
    (h : Redeems ctx pk stack) : Accepted (evalList ctx [pk] stack) := by
  cases stack with
  | nil => exact h.elim
  | cons x rest => exact h.1

/-- After an output script that accepted the stack, the engine runs the redeem
script. -/
theorem redeem_script {x : Item} {rest : List Item} {v : PayToHash.View}
    (N : RedeemNeeds j lib d e k fee c S) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (closed : w.st.conditions = []) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0)
    (rich : 520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24 ≤ w.spare)
    (hold : Holding link j.pl.vm w.a.sp s.mem)
    (M : Middle (j.script S 1) w (btcdAMD64ExecuteLoopBase + word 31)
      (outer s.mem (w.a.sp - word 248)) q (x :: rest) v (2 * j.H.charge 24) s.mem u.mem)
    (list : v.list = j.pl.table ∧ v.count = 2 ∧ v.limit = 2)
    (index : v.index = 2 ∧ v.ordinal = 0 ∧ v.counted = 0) (few : v.items ≤ 1000)
    (run : Runs (btcdAMD64EngineStepBase + word 655) (w.a.sp - word 248) w.g u)
    (r0 : u.regs 0 = 0) :
    Served j.p lib (Outcome (j.script S 1) w link
      (Accepted (evalList j.ctx [x.bytes] (rest.map Item.bytes))) s) u := by
  have enough : _ + w.spare ≤ j.H.room s.mem := M.ready.enough
  have grown : j.H.room s.mem ≤ j.H.room u.mem + 2 * j.H.charge 24 := M.spent.grown.room
  have T := N.turn.script 1
  have deep := N.deep
  by_cases valid : Spend.Parses x.bytes
  swap
  · exact (M.refuses T.toTurnCode N.hash.image deep valid N.pay (by
      change j.fee ≤ j.H.room u.mem
      omega) top canonical hold rfl run r0).mono fun t broke =>
        .inl ⟨fun good => valid (parses_accepted good), broke⟩
  have hash : HashNeeds (j.script S 1) lib e fee := ⟨N.hash.image, N.hash.calls, N.hash.deep⟩
  have short : x.bytes.length ≤ 520 := (M.saved.stack.2.2.2 x (.head _)).2.2.1
  have size : x.bytes.length * j.fee ≤ 520 * j.fee := Nat.mul_le_mul_right _ short
  refine (restores T hash M N.two list few valid (by
    change j.H.charge 96 + j.H.charge 24 ≤ j.H.room u.mem
    omega) run r0).bind fun t1 ⟨new, heap, run1, self1, M1, fresh, even, read, header, rows,
      copies⟩ => ?_
  change Served j.p lib _ t1
  refine (selects T M1 ⟨rfl, rfl, index.1, index.2.1, index.2.2, rfl⟩ fresh even read header rows
    copies valid closed plain top hold (spare := 2 * j.H.charge 24) (by
      change 2 * j.H.charge 24 + (j.H.charge 96 + j.H.charge 24) +
        (x.bytes.length * j.fee + 2 * j.H.charge 24) ≤ j.H.room s.mem
      omega) run1 self1).bind fun t2 ⟨spent, out⟩ => ?_
  change Served j.p lib _ t2
  have left : j.H.room s.mem ≤ j.H.room t2.mem +
      (2 * j.H.charge 24 + (j.H.charge 96 + j.H.charge 24)) := spent.grown.room
  rcases out with ⟨none, halted⟩ | ⟨some, round⟩
  · refine .done (.inr ⟨rest, (j.script S 1).ctx, (j.script S 1).pl, w, s.mem, ?_, {
      halted := halted
      place := ⟨rfl, rfl, rfl, rfl, rfl⟩
      same := ⟨rfl, rfl⟩
      room := by
        change j.H.charge 24 ≤ j.H.room t2.mem
        omega
      plain := plain
      spent := ⟨0, .refl⟩ }⟩)
    rw [none, single_script, Script.Interpreter.run_nil]
    exact Iff.rfl
  refine (last_script (w := w.start (Hits (new, 96)) (rest.map Item.bytes) 0 (2 * j.H.charge 24))
    (N.redeem new x.ptr x.cap x.bytes even short valid)
    ⟨N.turn.code, N.turn.loop, N.turn.clear, N.turn.error, N.turn.deep⟩ ⟨rfl, rfl⟩ N.turn.version
    top canonical le_rfl (List.length_pos_iff.mpr some) round
    ((still_plain M.ready spent).trans plain)).mono fun t3 out => ?_
  refine (Outcome.before (j := j.script S 1) (w1 := w)
    (w2 := w.start (Hits (new, 96)) (rest.map Item.bytes) 0 (2 * j.H.charge 24))
    (ctx := { (j.script S 1).ctx with script := x.bytes })
    (pl := { (j.script S 1).pl with
      table := new, count := 3, index := 2, text := x.ptr, cap := x.cap }) .refl (turn_spent spent)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ out).congr ?_
  rw [single_script]
  exact Iff.rfl

/-- From the start of the output script the engine follows the rule. -/
theorem redeem_outcome (N : RedeemNeeds j lib d e k fee c S)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (start : w.pos = 0 ∧ w.st = .initial (items.map Item.bytes) 0)
    (rich : 520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24 ≤ w.spare)
    (h : Round (j.script S 1) w link s) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0)
    (limit : readLE s.mem (j.pl.vm + 144) 8 = 2)
    (saved : items ≠ [] → Saved j.p w.I s.mem j.pl.vm q items) :
    Served j.p lib (Outcome (j.script S 1) w link
      (Redeems j.ctx (S 1).1 (items.map Item.bytes)) s) s := by
  have T := N.turn.script 1
  have deep := N.deep
  have ready : Ready ((j.script S 1).under 256) w s.mem := h.step.ready
  obtain ⟨tail, eq, _⟩ := scriptHash_head N.lock
  have some : (S 1).1 ≠ [] := by
    rw [eq]
    exact List.cons_ne_nil _ _
  have rule := single_script j.ctx (S 1).1 (items.map Item.bytes)
  refine (runs_out (N.steps 1 (by decide)) T.toTurnCode top (by
    change j.H.charge 24 ≤ w.spare
    omega) canonical (by
      rw [start.1]
      exact List.length_pos_iff.mpr some) h).bind fun t out => ?_
  change Served j.p lib _ t
  rw [start.1, start.2] at out
  change (∃ e, Script.Interpreter.run { j.ctx with script := (S 1).1 } (S 1).1 _ = _ ∧ _) ∨
    ∃ w', Script.Interpreter.run { j.ctx with script := (S 1).1 } (S 1).1 _ = _ ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · rw [bad] at rule
    exact .done (.inl ⟨fun good => by have := redeems_first good; rwa [rule] at this, broke⟩)
  rw [result] at rule
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have plain1 : readLE t.mem (j.pl.vm + 392) 8 = 0 :=
    (went.rest_read ready (o := 384) (k := 48) 392 8 (by simp [restWords, word]) (by decide)).trans
      plain
  have limit1 : readLE t.mem (j.pl.vm + 144) 8 = 2 :=
    (went.rest_read ready (o := 128) (k := 32) 144 8 (by simp [restWords, word]) (by decide)).trans
      limit
  have full : items ≠ [] := by
    rintro rfl
    obtain ⟨e, bad⟩ := scriptHash_empty N.lock N.turn.base.1
    change evalList j.ctx [(S 1).1] [] = _ at rule
    rw [bad] at rule
    cases rule
  have saved1 := Saved.went (j := (j.script S 1).under 256) (saved full) went ready
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  refine (judges T N.check ready1 top closed ⟨rfl, N.two⟩ (N.mark _ _ ready1.extra) plain1 limit1
    saved1 canonical (by change 232 + d ≤ j.need ∧ 296 ≤ j.need; omega) (by
      rw [sameS]
      change 2 * j.H.charge 24 ≤ w.spare
      omega) run1 self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  have back {good : Prop} {v : State} (out : Outcome (j.script S 1) w1 link good t v) :
      Outcome (j.script S 1) w link good s v :=
    Outcome.before (w1 := w1) went (c2 := 0) .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      out
  rcases out with ⟨no, broke⟩ | ⟨yes, run2, r0, v, list, index, few, M⟩
  · refine .done (back (.inl ⟨fun good => no ?_, broke⟩))
    have := redeems_first good
    rwa [rule] at this
  cases items with
  | nil => exact absurd rfl full
  | cons x rest =>
    refine (redeem_script N top canonical closed plain1 (by rw [sameS]; exact rich) hold M list
      index few run2 r0).mono fun v out => (back out).congr ?_
    refine ⟨fun good => ⟨?_, good⟩, And.right⟩
    change Accepted (evalList j.ctx [(S 1).1] (List.map Item.bytes (x :: rest)))
    rw [rule]
    exact yes

end BtcLean.Impl.ISA.X86.Loop
