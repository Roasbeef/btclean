import BtcLean.Impl.ISA.X86.LoopRedeems

/-!
  # The three scripts of a P2SH input in btcd's loop on x86-64

  Checked claims:
  * From any place in the input script the loop has the outcome of the Script
    rule for the input script, the output script and the redeem script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State}
  {d e k fee c : Nat} {S : Scripts}

/-- An output script for P2SH has 23 bytes. -/
theorem RedeemNeeds.size (N : RedeemNeeds j lib d e k fee c S) : (S 1).1.length = 23 := by
  obtain ⟨tail, eq, length⟩ := scriptHash_head N.lock
  rw [eq, List.length_cons, List.length_cons, length]

/-- From the input script the engine follows the rule for a P2SH input. -/
theorem input_outcome (N : RedeemNeeds j lib d e k fee c S) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47)
    (rich : 543 * j.fee + j.H.charge 96 + 6 * j.H.charge 24 + c ≤ w.spare)
    (lt : w.pos < (S 0).1.length) (h : Round (j.script S 0) w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) :
    Served j.p lib (Outcome (j.script S 0) w link (Redeemed j.ctx (S 1).1 (stackOf
      (run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st))) s) s := by
  have T := N.turn.script 0
  have size := N.size
  have ready : Ready ((j.script S 0).under 256) w s.mem := h.step.ready
  refine (runs_out (N.steps 0 (by decide)) T.toTurnCode top (by
    change j.H.charge 24 ≤ w.spare
    omega) canonical lt h).bind fun t out => ?_
  change Served j.p lib _ t
  change (∃ e, run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st = _ ∧ _) ∨
    ∃ w', run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st = _ ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (.inl ⟨by rw [bad]; exact id, broke⟩)
  rw [result]
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have plain1 : readLE t.mem (j.pl.vm + 392) 8 = 0 :=
    (went.rest_read ready (o := 384) (k := 48) 392 8 (by simp [restWords, word]) (by decide)).trans
      plain
  have limit1 : readLE t.mem (j.pl.vm + 144) 8 = 2 :=
    (went.rest_read ready (o := 128) (k := 32) 144 8 (by simp [restWords, word]) (by decide)).trans
      limit
  have small : w1.st.stack.length ≤ 1000 := le_trans (Nat.le_add_right _ _) ready1.small
  have copy := N.copy _ small
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  have hash : HashNeeds (j.script S 0) lib e fee := ⟨N.hash.image, N.hash.calls, N.hash.deep⟩
  refine (saves T hash ready1 top closed rfl
    (show 1 < j.pl.count by rw [N.two]; decide) (List.length_pos_iff.mp (by omega))
    (N.mark _ _ ready1.extra) plain1
    (spare := 520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24) (by
      rw [sameS, size]
      change 23 * j.fee + (520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24) + j.H.charge 24 +
        j.H.charge (24 * w1.st.stack.length) ≤ w.spare
      omega) run1 self keeps hold).bind fun u ⟨q, items, eq, round, saved, spent⟩ => ?_
  change Served j.p lib _ u
  have plain2 := (still_plain ready1 (advance_turn spent)).trans plain1
  have limit2 : readLE u.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part (ready1.advance_kept spent).2
      (ready1.holds.engine.read.field 128 24 (by decide)).1 (off := 16) (k := 8) (by decide)
    change readLE u.mem (j.pl.vm + 128 + word 16) 8 = readLE t.mem (j.pl.vm + 128 + word 16) 8
      at this
    rw [show j.pl.vm + 128 + word 16 = j.pl.vm + 144 by rw [BitVec.add_assoc]; rfl] at this
    exact this.trans limit1
  refine (redeem_outcome (items := items) (w := w1.start (Hits (q, 24 * items.length)) w1.st.stack 0
    (520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24)) N top canonical ⟨rfl, by rw [← eq]; rfl⟩
    le_rfl round plain2 limit2 fun _ => saved).mono fun v out => ?_
  refine (Outcome.before (j := j.script S 0) (w1 := w1)
    (w2 := w1.start (Hits (q, 24 * items.length)) w1.st.stack 0
      (520 * j.fee + j.H.charge 96 + 5 * j.H.charge 24))
    (ctx := (j.script S 1).ctx) (pl := (j.script S 1).pl) went (turn_spent (advance_turn spent))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ out).congr ?_
  rw [← eq]
  exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
