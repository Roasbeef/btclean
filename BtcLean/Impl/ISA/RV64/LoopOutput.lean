import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.RV64.LoopFirst
import BtcLean.Impl.ISA.RV64.LoopRedeems
import BtcLean.Impl.ISA.RV64.LoopRuns
import BtcLean.Impl.ISA.RV64.LoopScripts

/-!
  # The output script of a P2SH input on RV64

  The loop runs the output script on the stack that the input script left. The
  engine holds a copy of this stack.

  Checked claims:
  * If the output script does not accept the stack, or if the redeem script does
    not parse, then the loop returns an error, and the Script rule fails.
  * Else the loop goes on with the redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context)

set_option maxRecDepth 100000

/-- What a P2SH input needs besides the needs of any script. -/
structure HashNeeds (j : Job) (lib : Library) (S : Scripts) : Prop where
  /-- The list has the input script and the output script. -/
  two : j.pl.count = 2
  /-- The engine knows that this is a P2SH input. -/
  marked : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 1
  /-- CheckErrorCondition. -/
  check : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib
  /-- The copy of the stack. -/
  save : ∀ I m, j.extra I m → SaveCode j.p lib j.H I m
  /-- The functions for the redeem script. -/
  redeem : ∀ v m, j.extra v.I m → RedeemCode (ground j v m) lib
  /-- The cost of the message for a malformed script. -/
  pay : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee
  /-- The stack for checkScriptParses. -/
  deep : 328 ≤ j.need
  /-- The output script fails on the empty stack. -/
  empty : ∃ e, evalList j.ctx [(S 1).1] [] = .error e

/-- What the end of the output script and the start of the redeem script may take
from the heap. -/
def hashCost (j : Job) : Nat :=
  j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) + j.fee + j.H.charge 96 + j.H.charge 24

variable {j : Job} {lib : Library} {S : Scripts} {link q : Word} {w : Turn} {s : State}
  {items : List Item}

/-- The output script has an opcode. -/
theorem HashNeeds.some (P : HashNeeds j lib S) : (S 1).1 ≠ [] := by
  obtain ⟨e, bad⟩ := P.empty
  intro none
  rw [none, evalList, Script.Interpreter.run_nil] at bad
  exact absurd bad (by simp [evalList, Script.ExecState.initial])

/-- The rule needs an output script that accepts. -/
theorem redeems_output {ctx : Context} {pk : List UInt8} {stack : List (List UInt8)}
    (h : Redeems ctx pk stack) : Accepted (evalList ctx [pk] stack) := by
  cases stack with
  | nil => exact h.elim
  | cons => exact h.1

/-- The loop runs the output script and goes on with the redeem script. -/
theorem output_runs (N : StepNeeds (Job.at_ j S 1) lib) (T : TurnNeeds j lib S)
    (P : HashNeeds j lib S) (first : j.pl.index ≤ 1) (top : 40 ≤ w.a.top)
    (h : Round (Job.at_ j S 1) w link s)
    (fresh : w.st = .initial (items.map Item.bytes) 0 ∧ w.pos = 0)
    (saved : Saved j.p w.I s.mem j.pl.vm q items) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0)
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2) (records : Span (Seen j.p w.I) j.pl.table 48)
    {spare : Nat} (rich : ∀ x ∈ items, x.bytes.length * j.fee + spare + hashCost j ≤ w.spare)
    (keep : 3 * j.H.charge 24 ≤ w.spare) :
    Served j.p lib (fun t =>
      (¬Redeems j.ctx (S 1).1 (items.map Item.bytes) ∧ Broke (Job.at_ j S 1) w link s t) ∨
      ∃ x rest w2 m, items = x :: rest ∧
        Accepted (evalList j.ctx [(S 1).1] (items.map Item.bytes)) ∧ Spend.Parses x.bytes ∧
        (∃ cost, Went ((Job.at_ j S 1).under 256) w w2 cost s.mem m) ∧ w2.st.conditions = [] ∧
        readLE m (j.pl.vm + 392) 8 = 0 ∧
        Resumed (Job.at_ j S 1) w2 link x rest spare m t) s := by
  have T1 := T.at_ first
  have ready : Ready ((Job.at_ j S 1).under 256) w s.mem := h.ready
  refine (runs N T1.toEndNeeds top (by change j.H.charge 24 ≤ _; omega) (by
    rw [fresh.2]
    exact List.length_pos_iff.mpr P.some) h).bind fun t out => ?_
  rw [fresh.1, fresh.2] at out
  change (∃ e, Script.Interpreter.run (Job.at_ j S 1).ctx (S 1).1 _ = .error e ∧ _) ∨
    ∃ w' : Turn, Script.Interpreter.run (Job.at_ j S 1).ctx (S 1).1 _ = .ok w'.st ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w2, good, closed, there⟩
  · have fails : evalList j.ctx [(S 1).1] (items.map Item.bytes) = .error e := by
      rw [evalList]
      exact bad ▸ rfl
    refine .done (.inl ⟨fun yes => ?_, broke⟩)
    have := redeems_output yes
    rw [fails] at this
    exact this
  have passes : evalList j.ctx [(S 1).1] (items.map Item.bytes) = .ok w2.st.stack := by
    rw [evalList]
    exact good ▸ rfl
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, pos1, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  have rest_ (o k off n : Nat) (mem : (j.pl.vm + word o, k) ∈ restWords j.pl.vm)
      (inner : o ≤ off ∧ off + n ≤ o + k ∧ o + k ≤ 440) :
      readLE m (j.pl.vm + word off) n = readLE s.mem (j.pl.vm + word off) n :=
    went.rest_read ready off n mem inner
  have plain1 := (rest_ 384 48 392 8 (by simp [restWords, word]) (by decide)).trans plain
  have cap1 := (rest_ 128 32 144 8 (by simp [restWords, word]) (by decide)).trans cap
  have extra : j.extra w2.I m := ready1.extra
  have saved1 : Saved j.p w2.I m j.pl.vm q items :=
    Saved.went (j := (Job.at_ j S 1).under 256) saved went ready
  have scripts : readLE m (j.pl.vm + 128) 8 = j.pl.table ∧ readLE m (j.pl.vm + 136) 8 = word 2 := by
    have := ready1.holds.engine.scripts
    rw [← P.two]
    exact this
  refine (judges (s := ⟨btcdRV64EngineStepBase + word 272, r, m⟩) T1 P.check ready1 top closed
    ⟨rfl, P.two⟩ (P.marked _ _ extra) saved1 (by
      rw [sameS]
      change j.H.charge 24 + j.H.charge 24 + j.H.charge 24 ≤ _
      omega) sp1 g1 five keeps hold rfl).bind fun t out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc2, sp2, g2, nil2, M, listed, its, few, st⟩
  · refine .done (.inl ⟨fun yes => no ?_, broke.back went⟩)
    have := redeems_output yes
    rwa [passes] at this
  cases items with
  | nil =>
    obtain ⟨e, bad⟩ := P.empty
    exact absurd (bad.symm.trans passes) nofun
  | cons x rest =>
  obtain ⟨pc, r2, m2⟩ := t
  dsimp only at pc2 sp2 g2 nil2 M listed st
  subst pc2
  have small := (ready1.holds.engine.read.field 128 24 (by decide)).1
  have at_ (o : Nat) (fits : o + 8 ≤ 24) :
      readLE m2 (j.pl.vm + 128 + word o) 8 = readLE m (j.pl.vm + 128 + word o) 8 :=
    read_part listed small fits
  have l1 := at_ 8 (by decide)
  have l2 := at_ 16 (by decide)
  rw [BitVec.add_assoc] at l1 l2
  have cost2 := rich x (.head _)
  refine (M.redeems (S := S) (s := ⟨btcdRV64EngineStepBase + word 272, r, m⟩) (spare := spare) T1
    P.redeem P.pay P.deep top closed plain1
    (records.mono fun y s => ⟨s.1, (went.inputs y).mpr (.inl s.2)⟩)
    ⟨(read_first listed small (by decide)).trans scripts.1, l1.trans scripts.2, l2.trans cap1⟩
    st.1 few (by
      rw [sameS]
      unfold hashCost at cost2
      change x.bytes.length * j.fee + spare + (j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) +
        j.fee + j.H.charge 96 + j.H.charge 24) ≤ _
      exact cost2) sp2 g2 nil2 rfl).mono fun t out => ?_
  rcases out with ⟨bad, broke⟩ | ⟨parsed, more⟩
  · exact .inl ⟨fun yes => bad (parses_accepted yes.2), broke.back went⟩
  refine .inr ⟨x, rest, w2, m, rfl, ?_, parsed, ⟨_, went⟩, closed, plain1, more⟩
  rw [passes]
  exact yes

end BtcLean.Impl.ISA.RV64.Loop
