import BtcLean.Impl.ISA.X86.LoopRedeems

/-!
  # The three scripts of a P2SH input in btcd's loop on x86-64

  Checked claims:
  * From any place in the input script the loop returns the verdict of the rule for the input
    script, the output script and the redeem script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State}
  {d e k fee c spare : Nat} {S : Scripts} {F : Word → (Word → Prop) → Memory → Prop}
  {ex : List (Word × Nat)}
  {Good : List (List UInt8) → Prop} {Rule : List UInt8 → List (List UInt8) → Prop}

/-- An output script for P2SH has 23 bytes. -/
theorem RedeemNeeds.size (N : RedeemNeeds j lib d e k fee c S) : (S 1).1.length = 23 := by
  obtain ⟨tail, eq, length⟩ := scriptHash_head N.lock
  rw [eq, List.length_cons, List.length_cons, length]

/-- From the input script the engine follows the rule for a P2SH input. -/
theorem input_over (N : RedeemNeeds j lib d e k fee c S) (E : Ending j lib S ex spare F Good Rule)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (rich : 543 * j.fee + spare + j.H.charge 96 + 4 * j.H.charge 24 + c ≤ w.spare)
    (lt : w.pos < (S 0).1.length) (h : Round (j.script S 0) w link s) (facts : F w.g w.I s.mem)
    (leaves : ∀ stack, stackOf (run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st) =
      .ok stack → Good stack)
    (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) :
    Served j.p lib (Over (j.script S 0) w link ex (RedeemedBy Rule j.ctx (S 1).1 (stackOf
      (run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st))) s.mem) s := by
  have T := N.turn.script 0
  have size := N.size
  have ready : Ready ((j.script S 0).under 256) w s.mem := h.step.ready
  refine (runs_out (N.steps 0 (by decide)) T.toTurnCode top (by
    change j.H.charge 24 ≤ w.spare
    omega) canonical lt h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  change (∃ e, run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st = _ ∧ _) ∨
    ∃ w', run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st = _ ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact id))
  rw [result] at leaves ⊢
  have good : Good w1.st.stack := leaves _ rfl
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have facts1 := E.went facts ready went
  have limit1 : readLE t.mem (j.pl.vm + 144) 8 = 2 :=
    (went.rest_read ready.toPrimed (o := 128) (k := 32) 144 8 (by simp [restWords, word]) (by
      decide)).trans limit
  have small : w1.st.stack.length ≤ 1000 := le_trans (Nat.le_add_right _ _) ready1.small
  have copy := N.copy _ small
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  have hash : HashNeeds (j.script S 0) lib e fee := ⟨N.hash.image, N.hash.calls, N.hash.deep⟩
  refine (saves T hash ready1 top closed rfl
    (show 1 < j.pl.count by rw [N.two]; decide) (List.length_pos_iff.mp (by omega))
    (N.mark _ _ ready1.extra) ((E.quiet _ _ _ facts1).imp_right And.left)
    (spare := 520 * j.fee + spare + j.H.charge 96 + 3 * j.H.charge 24) (by
      rw [sameS, size]
      change 23 * j.fee + (520 * j.fee + spare + j.H.charge 96 + 3 * j.H.charge 24) +
        j.H.charge 24 + j.H.charge (24 * w1.st.stack.length) ≤ w.spare
      omega) run1 self keeps hold).bind fun u ⟨q, items, eq, round, saved, spent⟩ => ?_
  change Served j.p lib _ u
  have facts2 := E.turned (J := Hits (q, 24 * items.length)) facts1 ready1 (advance_turn spent)
  have limit2 : readLE u.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part (ready1.advance_kept spent).2
      (ready1.holds.engine.read.field 128 24 (by decide)).1 (off := 16) (k := 8) (by decide)
    change readLE u.mem (j.pl.vm + 128 + word 16) 8 = readLE t.mem (j.pl.vm + 128 + word 16) 8
      at this
    rw [show j.pl.vm + 128 + word 16 = j.pl.vm + 144 by rw [BitVec.add_assoc]; rfl] at this
    exact this.trans limit1
  refine (redeem_over (items := items) (w := w1.start (Hits (q, 24 * items.length)) w1.st.stack 0
    (520 * j.fee + spare + j.H.charge 96 + 3 * j.H.charge 24)) N E top canonical
    ⟨rfl, by rw [← eq]; rfl⟩ le_rfl round facts2 (by rwa [← eq]) limit2 fun _ => saved).mono
    fun v L => ?_
  refine Over.back (Over.placed (j := j.script S 0) (w1 := w1) (L.congr ?_)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (turn_spent (advance_turn spent))) went
  rw [← eq]
  exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
