import BtcLean.Impl.ISA.RV64.TreePathStart
import BtcLean.Impl.ISA.RV64.WitnessStartLongRuns

/-!
  # verifyWitnessProgram refuses a tapscript with too many items on RV64

  setStack takes every item of the witness, also if its table must be longer. The function counts
  the items after this call. With more than 1,000 items it returns an error.

  Checked claims:
  * `Chosen.crowds`: the function returns an error for a tapscript that starts with more than
    1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessTree (tapExceeds)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {J : Word → Prop} {script : List UInt8} {text prog : Word}
  {e depth fee size rate d : Nat} {rest front : List Item} {t : State} {post : State → Prop}

/-- What the function takes from the heap at most until it refuses `n` items. -/
def Ask.crowdPrice (A : Ask) (rate n : Nat) : Nat :=
  A.G.H.charge 96 + (A.G.H.charge 24 + 3 * n * rate) + A.G.H.charge 24

/-- The function returns an error for a tapscript that starts with more than 1,000 items. -/
theorem Chosen.crowds (C : Chosen A (tapSite rest.length) J 0 script text size t)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate)
    (items : A.items = front ++ rest) (many : 1000 < rest.length) (few : rest.length < 2 ^ 28)
    (known : Tapped A prog A.G.start) (fields : Untouched A)
    (even : A.link &&& ~~~1 = A.link) (rich : A.crowdPrice rate rest.length ≤ A.G.H.room A.G.start)
    (bad : ∀ u, Leaving A.G A.f A.longWrites (A.crowdPrice rate rest.length) A.link u →
      u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  unfold Ask.crowdPrice at rich bad
  refine C.lists (n := rest.length) H (.inr (.inr ⟨_, rfl⟩))
    (by simp [Ask.chosen, tapSite]) (C.site.phase.room (by omega)) fun u arr capacity K _ R => ?_
  refine (R.stacks_long H L (by simp only [tapSite]; decide) items few
    (R.phase.room (by omega))).bind fun v ⟨main, rows, whole, _, _, settled, S⟩ => ?_
  have at_ (o : Nat) (inner : o + 8 ≤ 32) := whole.program fields H.stage.frame.held
    H.stage.read.1 (off := o) (k := 8) inner
  have one := at_ 0 (by decide)
  have two := at_ 8 (by decide)
  rw [show A.G.vm + 384 + word 0 = A.G.vm + 384 from BitVec.add_zero _] at one
  rw [show A.G.vm + 384 + word 8 = A.G.vm + 392 from BitVec.add_assoc _ _ _] at two
  have left : A.G.H.room A.G.start ≤ A.G.H.room v.mem +
      (0 + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate)) :=
    whole.spent.grown.room
  have code := S.site.code settled.code
  obtain ⟨_, r, m⟩ := v
  obtain ⟨⟨pc, stack, thread, P⟩, count, -⟩ := S
  dsimp only at pc stack thread P count code one two whole left
  subst pc
  have b := P.body (qs := []) nofun
  refine Served.block (tapExceeds code.self.2.2 code.self.1 b.low.1 b.low.2.2 H.stage.read
    H.stage.lined.1 stack (P.words (392, A.G.vm) (.tail _ (.head _)))
    (two.trans known.1) known.2.1 (one.trans known.2.2) count many (by omega)) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
  dsimp only at pc sp g mem
  subst m1
  have at_ : Site (A.moved K m main rows).G (fun _ => False) A.f A.d (A.moved K m main rows).rs []
      0 A.words 1508 ⟨_, r1, m⟩ := ⟨pc, sp, g.trans thread, P⟩
  refine (at_.fails (by decide) code (link := A.link) (.head _) even
    rfl (by simp [Ask.words, WitnessStart.kept])
    (show A.G.H.charge 24 ≤ A.G.H.room m by omega)).bind
    fun u ⟨leaves, some_⟩ => bad u ((whole.leaves leaves).raise (fun _ mem => mem) (by
      change 0 + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate) +
        (0 + A.G.H.charge 24) ≤ _
      omega)) some_

end BtcLean.Impl.ISA.RV64.WitnessStart
