import BtcLean.Impl.ISA.RV64.BoolPop
import BtcLean.Impl.ISA.RV64.FinalCheckCode

/-!
  # btcd's CheckErrorCondition on RV64

  After a script CheckErrorCondition decides about the main stack. The top item
  must be true. After a witness program it must also be the only item.

  Checked claims:
  * The function returns nil if and only if the stack meets these rules, for
    every stack and every item.
  * Then it leaves the other items on the stack.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- What CheckErrorCondition needs besides the stack. -/
structure CheckCode (G : Ground) (lib : Library) : Prop where
  /-- CheckErrorCondition. -/
  text : Linked G.p G.I G.start (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition)
  /-- PopBool and nipN. -/
  bool : BoolCode G lib
  /-- The conversion of an error. -/
  box : BoxCode G lib

/-- The rule for the final stack: the top item is true, and with `clean` it is
the only one. -/
def Passes (clean : Bool) : List Item → Prop
  | [] => False
  | x :: rest => castToBool x.bytes = true ∧ (clean = true → rest = [])

/-- The engine is behind the last script. -/
def FinalCheck.Behind (vm : Word) (m : Memory) : Prop :=
  ∃ i k, readLE m (vm + 152) 8 = word i ∧ readLE m (vm + 136) 8 = word k ∧ i < 2 ^ 63 ∧ k ≤ i

/-- What CheckErrorCondition returns. -/
def Judged (G : Ground) (clean : Bool) (items : List Item) (r : Nat → Word) (heap : Memory) :
    Prop :=
  (Passes clean items ∧ r 10 = 0 ∧ r 11 = 0 ∧ Items G items.tail heap) ∨
    (¬Passes clean items ∧ r 10 ≠ 0)

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d : Nat} {clean : Bool}

open FinalCheck BoolPop

/-- CheckErrorCondition decides about the final stack. -/
theorem checkErrorCondition (code : CheckCode G lib)
    (c : Calls G d btcdRV64CheckErrorConditionBase s) (deep : 208 ≤ d)
    (st : Items G items s.mem) (few : items.length ≤ G.rows) (self : s.regs 10 = G.vm)
    (mode : ∀ heap, GoSpent G.H (s.regs 2) [] 0 s.mem heap →
      Rules G.p G.vm (s.regs 11) heap clean ∧ Behind G.vm heap)
    (room : G.H.charge 24 + G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t →
      GoSpent G.H (s.regs 2) [(G.vm + 296, 8)] (G.H.charge 24 + G.H.charge 24) s.mem t.mem →
      Judged G clean items t.regs t.mem → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self mode room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 48 := ⟨r 2 - word 48, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e mode
  replace k : ∀ t : State, t.pc = r 1 &&& ~~~1 → t.regs 2 = f + word 48 → t.regs 27 = G.g →
      GoSpent G.H (f + word 48) [(G.vm + 296, 8)] (G.H.charge 24 + G.H.charge 24) m t.mem →
      Judged G clean items t.regs t.mem → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc.trans even, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [eq]; exact spent) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have wide := e.wide
  have write' : Span G.p.writable f 48 := by simpa using write.field 0 48 (by decide)
  refine .block (opened (code.text.now e.frame) code.text.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact bound) write' align)
    fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, last0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 self0 last0 mem0
  subst pc0
  have b0 (rs) (only : ∀ r ∈ rs, r ∈ home G) : Body G f 160 48 0 rs m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (0, 8, r 1)]) e (by decide) (by omega) rfl only rfl rfl
  obtain ⟨rules, behind⟩ := mode m0 (spent_drop (b0 [] (by simp)).spent le_rfl)
  replace b0 := b0 [(G.vm + 296, 8)] (by simp [home])
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 0) (st := [(0, 8, r 1), (0, 8, r 1)]) e (by decide) (by omega)
      rfl rfl st
  have enter0 : Stage G ⟨f, 160, 48⟩ m0 := b0.stage.enter le_rfl (by dsimp only; omega)
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using b0.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  have pay := b0.spent.grown.room
  have lined := e.lined.1
  have slot : DataAccess G.p.readable (G.vm + 296) 8 :=
    Spend.rvSlot e.read lined (by decide) (by decide) (by decide)
  have depth : readLE m0 (G.vm + 296) 8 = word items.length := st0.1
  have self1 := self0.trans self
  -- An error block ends the function.
  have errors {off next : Nat} {cond : (Nat → Word) → Memory → Permissions → Prop}
      {r1 : Nat → Word} {m1 : Memory} (fills : Fills off next cond)
      (one : next = 148 ∨ next = 246 ∨ next = 340 ∨ next = 404)
      (b1 : Body G f 160 48 0 [(G.vm + 296, 8)] m (G.H.charge 24) [(0, r 1)] m1)
      (is : cond r1 m1 G.p) (sp1 : r1 2 = f) (g1 : r1 27 = G.g) (bad : ¬Passes clean items) :
      Served G.p lib out ⟨btcdRV64CheckErrorConditionBase + word off, r1, m1⟩ := by
    refine .block (fills _ _ _ _ (code.text.now b1.stage.frame) code.text.1 sp1 write' align is)
      fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, type2, value2, x, y, z, mem2⟩ => ?_
    dsimp only at pc2 link2 sp2 g2 type2 value2 mem2
    subst pc2
    have b2 := b1.puts (q := [(0, r 1)]) (st := [(24, 8, x), (32, 8, y), (40, 8, z)])
      (by decide) rfl rfl
    rw [← mem2] at b2
    refine b2.box code.box link2 (by rcases one with rfl | rfl | rfl | rfl <;> decide) sp2 type2
      value2 rfl (by decide) rfl (by decide) (by decide) room
      fun ⟨_, r3, m3⟩ pc3 sp3 g3 b3 _ => ?_
    dsimp only at pc3 sp3 g3 b3
    subst pc3
    have back := b3.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (fails one (code.text.now b3.stage.frame) code.text.1 sp3 back load)
      fun t ⟨pc, sp, g, err, mem⟩ =>
        k t pc sp (g.trans (g3.trans (g2.trans g1))) ?_ (.inr ⟨bad, by rw [err]; decide⟩)
    rw [mem]
    exact spent_drop b3.spent le_rfl
  have b0' := b0.raise (Nat.zero_le (G.H.charge 24))
  obtain ⟨i, n, index, count, small, done⟩ := behind
  have ready : ∀ x, r0 10 + x = G.vm + x := fun x => by rw [self1]
  by_cases one : clean = true → items.length = 1
  swap
  · -- A witness program leaves another number of items.
    obtain ⟨rfl, ne⟩ : clean = true ∧ items.length ≠ 1 := by
      rw [Classical.not_imp] at one
      exact one
    have bad : ¬Passes true items := by
      cases items with
      | nil => exact id
      | cons x rest => exact fun ⟨_, h⟩ => ne (by rw [h rfl]; rfl)
    have crowd : Crowds items.length r0 m0 G.p := by
      unfold Crowds
      rw [self1]
      exact ⟨last0.trans rules.1, e.read, lined, ⟨i, n, index, count, small, done⟩, rules.2.2.1,
        depth, by omega, ne⟩
    rcases rules.2.2.2 with ⟨tap, version⟩ | ⟨tap, version, access, must⟩
    · exact errors crowded_old (.inl rfl) b0' ⟨crowd, by rw [self1]; exact ⟨tap, version⟩⟩ sp0
        (g0.trans thread) bad
    · exact errors crowded_tap (.inr (.inl rfl)) b0' ⟨crowd, by
        rw [self1]; exact ⟨rules.2.1, tap, version, access, must⟩⟩ sp0 (g0.trans thread) bad
  refine .block (allows (code.text.now b0.stage.frame) code.text.1 self1 last0 e.read lined index
    count small done depth (by omega) rules one) fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self2, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 self2 mem1
  subst pc1 mem1
  cases items with
  | nil =>
    exact errors empty (.inr (.inr (.inr rfl))) b0' ⟨by rw [self2]; exact depth, by
      rw [self2]; exact slot⟩ (sp1.trans sp0) (g1.trans (g0.trans thread)) id
  | cons x rest =>
    refine .block (asks (code.text.now b0.stage.frame) code.text.1 self2 slot depth (by omega)
      (by simp)) fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, self3, mem2⟩ => ?_
    dsimp only at pc2 link2 sp2 g2 self3 mem2
    subst pc2 mem2
    have calls : Calls G 160 btcdRV64PopBoolBase ⟨btcdRV64PopBoolBase, r2, m2⟩ :=
      ⟨rfl, by dsimp only; rw [link2]; decide, g2.trans (g1.trans (g0.trans thread)), by
        dsimp only; rw [sp2, sp1, sp0]; exact enter0⟩
    refine popBool code.bool calls le_rfl st0 few self3 (by dsimp only; omega)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent ⟨value, fine, st1⟩ => ?_
    dsimp only at pc3 sp3 g3 spent value fine st1
    rw [link2] at pc3
    subst pc3
    have sp4 := sp3.trans (sp2.trans (sp1.trans sp0))
    have g4 := g3.trans (g2.trans (g1.trans (g0.trans thread)))
    rw [sp2, sp1, sp0] at spent
    have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide)
      (by decide)
    rw [Nat.zero_add] at b1
    have back := b1.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    by_cases yes : castToBool x.bytes = true
    · rw [ite_eq_left yes] at value
      refine .block (accepts (code.text.now b1.stage.frame) code.text.1 sp4 back load fine value)
        fun t ⟨pc, sp, g, ten, eleven, mem⟩ =>
          k t pc sp (g.trans g4) ?_ (.inl ⟨⟨yes, fun strict => ?_⟩, ten, eleven, by
            rw [mem]; exact st1⟩)
      · rw [mem]
        exact spent_drop b1.spent (Nat.le_add_right _ _)
      · exact List.length_eq_zero_iff.mp (Nat.succ_inj.mp (one strict))
    · rw [ite_eq_right yes] at value
      exact errors refuses (.inr (.inr (.inl rfl))) b1 ⟨fine, value⟩ sp4 g4 fun h => yes h.1

end BtcLean.Impl.ISA.RV64
