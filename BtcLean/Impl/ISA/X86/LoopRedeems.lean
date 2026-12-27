import BtcLean.Impl.ISA.LoopRedeemBy
import BtcLean.Impl.ISA.X86.LoopEnding
import BtcLean.Impl.ISA.X86.LoopJudge
import BtcLean.Impl.ISA.X86.LoopLast
import BtcLean.Impl.ISA.X86.LoopRefused
import BtcLean.Impl.ISA.X86.LoopSelect

/-!
  # The output script and the redeem script of a P2SH input on x86-64

  The loop starts the output script, and the engine has a copy of the stack. The
  redeem script is any script on the top of this stack.

  Checked claims:
  * The loop returns nil exactly if the output script accepts the stack and the rule for the
    redeem script holds.
  * For a redeem script without a witness program this rule is a run on the items below it.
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

variable {j : Job} {lib : Library} {w : Turn} {link q : Word} {s u : State}
  {items : List Item} {d e k fee c spare : Nat} {S : Scripts}
  {ex : List (Word × Nat)} {F : Word → (Word → Prop) → Memory → Prop}
  {Good : List (List UInt8) → Prop}
  {Rule : List UInt8 → List (List UInt8) → Prop}

/-- A redeem script without a witness program is the last script. -/
theorem plain_ends (N : RedeemNeeds j lib d e k fee c S) :
    Ending j lib S [] (2 * j.H.charge 24) (fun _ _ m => readLE m (j.pl.vm + 392) 8 = 0)
    (fun _ => True) (RunsAlone j.ctx) where
  steady fits g I J m heap plain _ last := by
    have := read_part last (show (j.pl.vm + 384).toNat + 48 ≤ 2 ^ 64 by
      rw [BitVec.toNat_add, show (384 : Word).toNat = 384 by decide]
      omega) (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans plain
  quiet _ _ _ plain := .inl plain
  parses _ _ := parses_accepted
  exits {w link new x rest m t} _ small valid top canonical plain h := by
    have T := N.turn.script 1
    have deep := N.deep
    have area : j.need + 256 ≤ w.a.depth := h.ready.area.1
    obtain ⟨cost, spent⟩ := h.spent
    have fields := (h.ready.turn_kept spent).2
    have room : _ + 2 * j.H.charge 24 ≤ j.H.room t.mem := h.room
    rcases h.place with ⟨none, halted⟩ | ⟨some, round, _⟩
    · refine (halted.leaves (clean := false) T.toTurnCode N.check top (by omega) canonical (by
        change j.H.charge 24 ≤ j.H.room t.mem
        omega) fun heap one two => rules_base h.ready.holds.engine
          (fun x mem => (one x (halted.kept.2.safe x mem) (halted.kept.2.off x mem)).trans
            (halted.kept.1 x mem))
          (fun x mem => (two x mem).trans (fields x mem)) N.turn.base.2 (.inl plain)).mono
        fun u L => L.over.congr ?_
      unfold RunsAlone
      rw [none, single_script, Script.Interpreter.run_nil]
      exact Iff.rfl
    have still : readLE t.mem (j.pl.vm + 392) 8 = 0 := by
      have := read_part fields (h.ready.holds.engine.read.field 384 48 (by decide)).1 (off := 8)
        (k := 8) (by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans plain
    refine (last_runs (clean := false)
      (w := w.start (Hits (new, 72)) (rest.map Item.bytes) 0 (2 * j.H.charge 24))
      (N.redeem new x.ptr x.cap x.bytes h.lined small valid)
      ⟨N.turn.code, N.turn.loop, N.turn.clear, N.turn.error, N.turn.deep⟩ N.check rfl
      (show 3 < 2 ^ 61 by decide) (.inl ⟨rfl, .inl still⟩) N.turn.version top canonical le_rfl
      (List.length_pos_iff.mpr some) (fun _ same fields =>
        rules_base round.step.ready.holds.engine same fields N.turn.base.2 (.inl still))
      round.approach).mono fun u L => ?_
    refine Over.placed (j := j.script S 1) (w1 := w) (L.congr ?_)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (turn_spent spent)
    unfold RunsAlone
    rw [single_script]
    change (∃ st, run { j.ctx with script := x.bytes } x.bytes (.initial (rest.map Item.bytes) 0) =
      .ok st ∧ _) ↔ _
    cases run { j.ctx with script := x.bytes } x.bytes (.initial (rest.map Item.bytes) 0) with
    | error e => exact ⟨nofun, False.elim⟩
    | ok st => exact ⟨fun ⟨_, eq, good⟩ => Except.ok.inj eq ▸ good, fun good => ⟨_, rfl, good⟩⟩

/-- After an output script that accepted the stack, the engine runs the redeem
script. -/
theorem redeem_script {x : Item} {rest : List Item} {v : PayToHash.View}
    (N : RedeemNeeds j lib d e k fee c S) (E : Ending j lib S ex spare F Good Rule)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47) (closed : w.st.conditions = [])
    (facts : F w.g w.I s.mem) (good : Good (x.bytes :: rest.map Item.bytes))
    (rich : 520 * j.fee + spare + j.H.charge 96 + 3 * j.H.charge 24 ≤ w.spare)
    (hold : Holding link j.pl.vm w.a.sp s.mem)
    (M : Middle (j.script S 1) w (btcdAMD64ExecuteLoopBase + word 31)
      (outer s.mem (w.a.sp - word 248)) q (x :: rest) v (2 * j.H.charge 24) s.mem u.mem)
    (list : v.list = j.pl.table ∧ v.count = 2 ∧ v.limit = 2)
    (index : v.index = 2 ∧ v.ordinal = 0 ∧ v.counted = 0) (few : v.items ≤ 1000)
    (run : Runs (btcdAMD64EngineStepBase + word 655) (w.a.sp - word 248) w.g u)
    (r0 : u.regs 0 = 0) :
    Served j.p lib (Over (j.script S 1) w link ex (Rule x.bytes (rest.map Item.bytes)) s.mem)
      u := by
  have enough : _ + w.spare ≤ j.H.room s.mem := M.ready.enough
  have grown : j.H.room s.mem ≤ j.H.room u.mem + 2 * j.H.charge 24 := M.spent.grown.room
  have T := N.turn.script 1
  have deep := N.deep
  by_cases valid : Spend.Parses x.bytes
  swap
  · exact (M.refuses T.toTurnCode N.hash.image deep valid N.pay (by
      change j.fee ≤ j.H.room u.mem
      omega) top canonical hold rfl run r0).mono fun t broke =>
        broke.over fun good => valid (E.parses _ _ good)
  have hash : HashNeeds (j.script S 1) lib e fee := ⟨N.hash.image, N.hash.calls, N.hash.deep⟩
  have short : x.bytes.length ≤ 520 := (M.saved.stack.2.2.2 x (.head _)).2.2.1
  have size : x.bytes.length * j.fee ≤ 520 * j.fee := Nat.mul_le_mul_right _ short
  refine (restores T hash M N.two list few valid (by
    change j.H.charge 96 + j.H.charge 24 ≤ j.H.room u.mem
    omega) run r0).bind fun t1 ⟨new, heap, run1, self1, M1, made, even, header, rows,
      copies⟩ => ?_
  change Served j.p lib _ t1
  refine (selects T M1 ⟨rfl, rfl, index.1, index.2.1, index.2.2, rfl, rfl⟩ made even header rows
    copies valid closed ((E.quiet _ _ _ facts).imp_right fun all => all.2 _ good _ (.head _)) top
      hold
    (spare := spare) (by
      change 2 * j.H.charge 24 + (j.H.charge 96 + j.H.charge 24) +
        (x.bytes.length * j.fee + spare) ≤ j.H.room s.mem
      omega) run1 self1).bind fun t2 resumed => ?_
  exact E.exits good short valid top canonical facts resumed

/-- From the start of the output script the engine follows the rule. -/
theorem redeem_over (N : RedeemNeeds j lib d e k fee c S) (E : Ending j lib S ex spare F Good Rule)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (start : w.pos = 0 ∧ w.st = .initial (items.map Item.bytes) 0)
    (rich : 520 * j.fee + spare + j.H.charge 96 + 3 * j.H.charge 24 ≤ w.spare)
    (h : Round (j.script S 1) w link s) (facts : F w.g w.I s.mem)
    (good : Good (items.map Item.bytes))
    (limit : readLE s.mem (j.pl.vm + 144) 8 = 2)
    (saved : items ≠ [] → Saved j.p w.I s.mem j.pl.vm q items) :
    Served j.p lib (Over (j.script S 1) w link ex
      (RedeemsBy Rule j.ctx (S 1).1 (items.map Item.bytes)) s.mem) s := by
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
      exact List.length_pos_iff.mpr some) h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  rw [start.1, start.2] at out
  change (∃ e, run { j.ctx with script := (S 1).1 } (S 1).1 _ = _ ∧ _) ∨
    ∃ w', run { j.ctx with script := (S 1).1 } (S 1).1 _ = _ ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · rw [bad] at rule
    exact .done (broke.over fun yes => by have := redeemsBy_output yes; rwa [rule] at this)
  rw [result] at rule
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have facts1 := E.went facts ready went
  have limit1 : readLE t.mem (j.pl.vm + 144) 8 = 2 :=
    (went.rest_read ready.toPrimed (o := 128) (k := 32) 144 8 (by simp [restWords, word]) (by
      decide)).trans limit
  have full : items ≠ [] := by
    rintro rfl
    obtain ⟨e, bad⟩ := scriptHash_empty N.lock N.turn.base.1
    change evalList j.ctx [(S 1).1] [] = _ at rule
    rw [bad] at rule
    cases rule
  have saved1 := Saved.went (j := (j.script S 1).under 256) (saved full) went ready.toPrimed
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  refine (judges T N.check ready1 top closed ⟨rfl, N.two⟩ (N.mark _ _ ready1.extra) limit1
    saved1 canonical (by change 232 + d ≤ j.need ∧ 296 ≤ j.need; omega) (by
      rw [sameS]
      change 2 * j.H.charge 24 ≤ w.spare
      omega) run1 self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, run2, r0, v, list, index, few, M⟩
  · refine .done (Over.back (broke.over fun good => no ?_) went)
    have := redeemsBy_output good
    rwa [rule] at this
  cases items with
  | nil => exact absurd rfl full
  | cons x rest =>
    refine (redeem_script N E top canonical closed facts1 good (by rw [sameS]; exact rich) hold M
      list index few run2 r0).mono fun v out => (out.congr ?_).back went
    refine ⟨fun good => ⟨?_, good⟩, And.right⟩
    change Accepted (evalList j.ctx [(S 1).1] (List.map Item.bytes (x :: rest)))
    rw [rule]
    exact yes

end BtcLean.Impl.ISA.X86.Loop
