import BtcLean.Impl.ISA.RV64.ExecuteCastScan
import BtcLean.Impl.ISA.RV64.NumberPop

/-!
  # btcd's PopBool on RV64

  PopBool removes the top item from the main stack and reads it as a Boolean
  value. OP_IF, OP_NOTIF, OP_VERIFY and the check at the end of a script use it.

  Checked claims:
  * On a stack with an item, PopBool returns the value of the Script rule and
    leaves the other items.
  * On an empty stack it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- What PopBool needs besides the stack. -/
structure BoolCode (G : Ground) (lib : Library) : Prop where
  /-- PopBool. -/
  text : Linked G.p G.I G.start (btcdRV64PopBoolBase, btcdRV64PopBool)
  /-- The removal of an item. -/
  nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The removal from an empty stack. -/
  none : NipFails G lib

/-- What PopBool returns: the value of the top item, or an error. The other
items stay on the stack. -/
def Tested (G : Ground) (items : List Item) (value err : Word) (heap : Memory) : Prop :=
  match items with
  | [] => err ≠ 0
  | x :: rest => value = (if castToBool x.bytes then 1 else 0) ∧ err = 0 ∧ Items G rest heap

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d : Nat} {p : Permissions} {m : Memory} {r : Nat → Word}

namespace BoolPop

/-- An empty range is no change. -/
theorem spent_drop {H : GoHeap} {sp b : Word} {rs : List (Word × Nat)} {cost more : Nat}
    {heap : Memory} (h : GoSpent H sp ((b, 0) :: rs) cost m heap) (le : cost ≤ more) :
    GoSpent H sp rs more m heap :=
  (show GoSpent H sp rs cost m heap from ⟨h.grown, fun x safe off => h.kept x safe fun r one =>
    (List.mem_cons.mp one).elim (fun eq => by rw [eq]; exact Nat.zero_le _) (off r)⟩).wider
      (fun _ h => h) le

/-- A byte as a word. -/
theorem byte_word {a : Word} {b : UInt8} (h : m a = b.toBitVec) : readLE m a 1 = word b.toNat := by
  rw [show readLE m a 1 = (m a).zeroExtend 64 by simp [readLE], h]
  apply BitVec.eq_of_toNat_eq
  simp [word]

/-- PopBool hands an error of nipN on. -/
theorem popFailed {ra sp : Word} (image : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (run : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (bad : r 13 ≠ 0) (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64PopBoolBase + 36, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.regs 11 = r 13 ∧
        t.regs 12 = r 14 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) :=
    Need.some.mpr run
  rv_block image
  rw [ite_eq_left (by simpa using bad)]
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

end BoolPop

open BoolPop

/-- PopBool takes a Boolean value off the main stack. -/
theorem popBool (code : BoolCode G lib) (c : Calls G d btcdRV64PopBoolBase s) (deep : 160 ≤ d)
    (st : Items G items s.mem) (few : items.length ≤ G.rows) (self : s.regs 10 = G.vm + 288)
    (room : G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) [(G.vm + 296, 8)] (G.H.charge 24) s.mem t.mem →
      Tested G items (t.regs 10) (t.regs 11) t.mem → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 24 := ⟨r 2 - word 24, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  replace k : ∀ t : State, t.pc = r 1 → t.regs 2 = f + word 24 → t.regs 27 = G.g →
      GoSpent G.H (f + word 24) [(G.vm + 296, 8)] (G.H.charge 24) m t.mem →
      Tested G items (t.regs 10) (t.regs 11) t.mem → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [eq]; exact spent) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 24 := by simpa using write.field 0 24 (by decide)
  refine .block (Execute.popEntry (code.text.now e.frame) code.text.1
    (Deletion.codeApart write' code.text.1.2) write' align eq
    (by rw [thread]; exact guard) (by rw [thread]; exact bound))
    fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 self0 mem0
  subst pc0
  have b0 : Body G f 136 24 0 [(G.vm + 296, 8)] m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1)]) e (by decide) (by omega) rfl (by simp [home]) rfl rfl
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 0) (st := [(0, 8, r 1)]) e (by decide) (by omega) rfl rfl st
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using b0.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  have enter0 : Stage G ⟨f, 136, 48⟩ m0 := b0.stage.enter le_rfl (by dsimp only; omega)
  refine .block (Execute.callNip (code.text.now b0.stage.frame) code.text.1 r0)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, zero1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 zero1 mem1
  subst pc1 mem1
  have calls : Calls G 136 btcdRV64NipNBase ⟨btcdRV64NipNBase, r1, m1⟩ :=
    ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans (g0.trans thread), by
      dsimp only; rw [sp1, sp0]; exact enter0⟩
  cases items with
  | nil =>
    refine code.none 136 _ out calls le_rfl st0 (self1.trans (self0.trans self)) zero1
      (by have := b0.spent.grown.room; dsimp only; omega)
      fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent bad => ?_
    dsimp only at pc2 sp2 g2 spent bad
    rw [link1] at pc2
    subst pc2
    rw [sp1, sp0] at spent
    have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide)
      (by decide)
    have fr1 := b1.stage.frame
    have back := b1.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (OpCheckSig.returns_arrive (popFailed (r := r2) (code.text.now fr1) code.text.1
      bad (sp2.trans (sp1.trans sp0)) back even load)) fun t ⟨pc, sp, g, err, _, mem⟩ =>
        k t pc sp (g.trans (g2.trans (g1.trans (g0.trans thread)))) ?_ (by rw [err]; exact bad)
    rw [mem]
    exact spent_drop b1.spent (by omega)
  | cons x rest =>
    refine .block (nipSome code.nip calls le_rfl st0 (by simpa using few)
      (self1.trans (self0.trans self)) zero1)
      fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, ptr2, len2, _, fine2, spent, count⟩ => ?_
    dsimp only at pc2 sp2 g2 ptr2 len2 fine2 spent count
    rw [link1] at pc2
    subst pc2
    rw [sp1, sp0] at spent
    have wide : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m1 m2 :=
      spent.wider (by simp) le_rfl
    have b1 := b0.step wide rfl (by decide) (by decide)
    have st1 : Items G rest m2 :=
      b0.stage.popped (front := [x]) st0 wide (by dsimp only; omega) count
    have fr1 := b1.stage.frame
    have back := b1.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    obtain ⟨span, view, short, _⟩ := e.item b1.stage (Stage.peek st)
    refine .block (OpCheckSig.returns_arrive (Execute.leavePopPayload (r := r2)
      (code.text.now fr1) code.text.1 (sp2.trans (sp1.trans sp0)) back even load fine2 ptr2 len2
      (by omega) (span.mono fun _ h => h.1) fun j hj => ?_)) fun t ⟨pc, sp, g, mem, ten, err, _⟩ =>
        k t pc sp (g.trans (g2.trans (g1.trans (g0.trans thread)))) ?_ ⟨ten, err, ?_⟩
    · exact byte_word (view j hj)
    · rw [mem]
      exact spent_drop b1.spent (Nat.zero_le _)
    · rw [mem]
      exact st1

end BtcLean.Impl.ISA.RV64
