import BtcLean.Impl.ISA.RV64.LoopEnding

/-!
  # The three scripts of a P2SH input on RV64

  The loop runs the input script and copies its stack. It runs the output script
  and then the redeem script on the copy. The end of the loop is a premise here.

  Checked claims:
  * The loop returns nil if and only if the Script rule accepts all three
    scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {S : Scripts} {link q : Word} {w : Turn} {s : State}
  {items : List Item} {spare big : Nat} {ex : List (Word × Nat)}
  {F : (Word → Prop) → Memory → Prop}
  {Good : List (List UInt8) → Prop} {Rule : List UInt8 → List (List UInt8) → Prop}

/-- From the output script to the exit of the loop. -/
theorem output_exits (N : StepNeeds (Job.at_ j S 1) lib) (E : Ending j lib S spare ex F Good Rule)
    (T : TurnNeeds j lib S) (P : HashNeeds j lib S) (first : j.pl.index ≤ 1) (top : 48 ≤ w.a.top)
    (h : Round (Job.at_ j S 1) w link s)
    (fresh : w.st = .initial (items.map Item.bytes) 0 ∧ w.pos = 0)
    (saved : Saved j.p w.I s.mem j.pl.vm q items) (facts : F w.I s.mem)
    (free : Widens j w ex) (good : Good (items.map Item.bytes))
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2)
    (records : Span (Seen j.p w.I) j.pl.table 48)
    (rich : 520 * j.fee + spare + hashCost j ≤ w.spare) :
    Served j.p lib (Over (Job.at_ j S 1) w link (ex ++ stretchWords (Job.at_ j S 1) w)
      (RedeemsBy Rule j.ctx (S 1).1 (items.map Item.bytes)) s.mem) s := by
  have small : ∀ x ∈ items, x.bytes.length * j.fee ≤ 520 * j.fee := fun x mem =>
    Nat.mul_le_mul_right _ (saved.stack.2.2.2 x mem).2.2.1
  refine (output_runs (spare := spare) E.parses N T P first (by omega) h fresh saved
    ((E.quiet _ _ facts).imp_right fun bare x mem =>
      bare.2 _ good _ (List.mem_map_of_mem mem)) cap records
    (fun x mem => by have := small x mem; omega)
    (by unfold hashCost at rich; omega)).bind fun t out => ?_
  rcases out with ⟨no, broke⟩ | ⟨x, rest, w2, m, rfl, yes, _, ⟨_, went⟩, closed, more⟩
  · exact .done ((broke.exits no).wider (fun _ => List.mem_append_right _) Iff.rfl)
  refine (E.exits good (saved.stack.2.2.2 x (.head _)).2.2.1
    (by rw [went.same.1]; exact top) (E.went facts h.ready went) (free.went went) more).mono
      fun u L => ?_
  have all := Over.back L went
  exact ⟨all.pc, all.stack, all.thread, all.verdict.trans ⟨fun last => ⟨yes, last⟩, And.right⟩,
    all.spent⟩

/-- What a P2SH input may take from the heap after its input script. The end of the
loop takes at most `spare` bytes, and `big` bounds the copy of the stack. -/
def redeemBudget (j : Job) (S : Scripts) (spare big : Nat) : Nat :=
  (S 1).1.length * j.fee + (520 * j.fee + spare + hashCost j) + j.H.charge 24 + big

/-- The same if the redeem script is the last script. -/
def hashBudget (j : Job) (S : Scripts) (big : Nat) : Nat :=
  redeemBudget j S (3 * j.H.charge 24) big

/-- From the input script to the exit of the loop. -/
theorem input_exits (N0 : StepNeeds (Job.at_ j S 0) lib) (N : StepNeeds (Job.at_ j S 1) lib)
    (E : Ending j lib S spare ex F Good Rule) (T : TurnNeeds j lib S) (P : HashNeeds j lib S)
    (left : ∀ stack, evalList j.ctx [(S 0).1] [] = .ok stack → Good stack)
    (first : j.pl.index = 0) (top : 48 ≤ w.a.top)
    (h : Round (Job.at_ j S 0) w link s) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (some : (S 0).1 ≠ []) (facts : F w.I s.mem) (free : Widens j w ex)
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2) (records : Span (Seen j.p w.I) j.pl.table 48)
    (copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big) (rich : redeemBudget j S spare big ≤ w.spare) :
    Served j.p lib (Over (Job.at_ j S 0) w link (ex ++ stretchWords (Job.at_ j S 0) w)
      (RedeemedBy Rule j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s.mem) s := by
  have T0 := T.at_ (i := 0) (by omega)
  have ready : Ready ((Job.at_ j S 0).under 256) w s.mem := h.ready
  unfold redeemBudget at rich
  refine (runs N0 T0.toEndNeeds (by omega) (by change j.H.charge 24 ≤ _; omega) (by
    rw [fresh.2]
    exact List.length_pos_iff.mpr some) h).bind fun t out => ?_
  rw [fresh.1, fresh.2] at out
  change (∃ e, Script.Interpreter.run (Job.at_ j S 0).ctx (S 0).1 _ = .error e ∧ _) ∨
    ∃ w' : Turn, Script.Interpreter.run (Job.at_ j S 0).ctx (S 0).1 _ = .ok w'.st ∧ _ at out
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, good, closed, there⟩
  · have fails : evalList j.ctx [(S 0).1] [] = .error e := by
      rw [evalList]
      exact bad ▸ rfl
    refine .done ((broke.exits ?_).wider (fun _ => List.mem_append_right _) Iff.rfl)
    rw [fails]
    exact id
  have passes : evalList j.ctx [(S 0).1] [] = .ok w1.st.stack := by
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
    went.rest_read ready.toPrimed off n mem inner
  have facts1 : F w1.I m := E.went facts ready went
  have cap1 := (rest_ 128 32 144 8 (by simp [restWords, word]) (by decide)).trans cap
  have extra : j.extra w1.I m := ready1.extra
  have few : w1.st.stack.length ≤ 1000 := by
    have : w1.st.stack.length + w1.st.altStack.length ≤ 1000 := ready1.small
    omega
  refine (saves (spare := 520 * j.fee + spare + hashCost j) T0 P.save ready1
    (by omega) closed rfl (by change 1 < j.pl.count; rw [P.two]; decide) P.some
    (P.marked _ _ extra) ((E.quiet _ _ facts1).imp_right And.left) (by
      have := copy _ few
      rw [sameS]
      change (S 1).1.length * j.fee + (520 * j.fee + spare + hashCost j) +
        j.H.charge 24 + j.H.charge (24 * w1.st.stack.length) ≤ _
      omega) sp1 g1 five keeps hold).bind fun t ⟨q, items, eq, round, saved, spent⟩ => ?_
  have turn := advance_turn spent
  have others := (ready1.turn_kept turn).2
  have listed := (ready1.advance_kept spent).2
  have engine := ready1.holds.engine.read
  have facts2 : F (fun x => w1.I x ∨ Hits (q, 24 * items.length) x) t.mem :=
    E.steady engine.1 _ _ _ _ facts1 (fun x mem =>
      ⟨.inl mem, (ready1.stretch (turn_spent turn)).1 x mem⟩) others
  have cap2 : readLE t.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part listed (engine.field 128 24 (by decide)).1 (off := 16) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans cap1
  rw [eq] at round
  refine (output_exits (j := j) (w := w1.start (Hits (q, 24 * items.length))
    (items.map Item.bytes) 0 (520 * j.fee + spare + hashCost j)) N E T P (by omega)
    top round ⟨rfl, rfl⟩ saved facts2
    ((free.went went).more (fun _ => .inl) rfl)
    (eq ▸ left _ passes) cap2
    (records.mono fun y s => ⟨s.1, .inl ((went.inputs y).mpr (.inl s.2))⟩) le_rfl).mono
    fun u L => ?_
  rw [passes, eq]
  exact Over.back (Over.after (j := Job.at_ j S 0) (w := w1) ⟨L.pc, L.stack, L.thread,
    L.verdict, L.spent⟩ ((turn_spent turn).wider (fun _ => List.mem_append_right ex) le_rfl)
      fun _ => id) went

end BtcLean.Impl.ISA.RV64.Loop
