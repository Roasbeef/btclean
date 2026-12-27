import BtcLean.Impl.ISA.RV64.ExecutePopTop
import BtcLean.Impl.ISA.RV64.NumberRead
import BtcLean.Impl.ISA.RV64.PopNumber
import BtcLean.Script.Interpreter.Operations

/-!
  # btcd's RV64 pop of a number from any stack

  The numeric opcodes take their operands with PopInt. It fails if the stack is
  empty or if the item has more than four bytes.

  Checked claims:
  * PopInt returns what the Script rule reads from the top item, or an error if
    the rule fails.
  * After a success the other items are still on the stack.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Script.Interpreter (readNumber)

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {x : Item}
  {items rest : List Item} {d : Nat} {p : Permissions} {m : Memory} {r : Nat → Word}

/-- nipN takes the top item off the main stack. -/
theorem nipSome (code : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN))
    (c : Calls G d btcdRV64NipNBase s) (deep : 136 ≤ d) (st : Items G (x :: rest) s.mem)
    (few : rest.length + 1 ≤ G.rows) (self : s.regs 10 = G.vm + 288) (zero : s.regs 11 = 0) :
    CheckedArrives G.p s (fun t => Back s t ∧ t.regs 10 = x.ptr ∧
      t.regs 11 = word x.bytes.length ∧ t.regs 12 = word x.cap ∧ t.regs 13 = 0 ∧
      GoSpent G.H (s.regs 2) [(G.vm + 296, 8)] 0 s.mem t.mem ∧
      readLE t.mem (G.vm + 296) 8 = word rest.length) := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self zero ⊢
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 136 := ⟨r 2 - word 136, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e ⊢
  have fr := e.frame
  obtain ⟨read, write, align⟩ := e.under deep rfl
  have write' : Span G.p.writable f 136 := by simpa using write.field 0 136 (by decide)
  have read' : Span G.p.readable f 8 := by simpa using read.field 0 8 (by decide)
  have base : G.vm + 288 + 8 = G.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have limit : G.vm + 288 + 16 = G.vm + 304 := by rw [BitVec.add_assoc]; rfl
  have main0 : G.main.toNat + 24 * G.rows ≤ 2 ^ 64 := e.rows.write.1
  have place := e.slot_in rest.length (by omega)
  have engine := e.read.1
  have low : (f + word 136).toNat = f.toNat + 136 := by
    have := write.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have back : f + word 136 - word 136 = f := BitVec.add_sub_cancel _ _
  have off {b : Word} {n : Nat} (away : Span (StackArea.Off ⟨f + word 136, d, 48⟩) b n) :
      DisjointRead f 136 b n := by
    have := fr.held.apart_low (k := 136) (n := 136) away deep (by dsimp only; omega)
    rwa [back] at this
  have row : Part (StackPush.slot G.main rest.length, 24) (G.main, 24 * G.rows) := by
    refine Part.at_ (s := (G.main, 24 * G.rows)) (word (24 * rest.length)) 24 ?_
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega
  have done := OpCheckSig.returns_arrive (Execute.nipTop (r := r) (m := m) (sp := f)
    (vm := G.vm + 288) (main := G.main) (d := rest.length) (by have := e.wide.2; omega)
    (code.now fr) code.1
    (Deletion.codeApart write' code.1.2) write' align ⟨align, read'⟩ eq
    (by rw [thread]; exact ⟨fr.guard.1, fr.guard.2.1⟩)
    (by
      have bound := fr.bound
      dsimp only at bound
      rw [thread, fr.read fr.guard.2.2]
      have := write.1
      rw [BitVec.toNat_add, show (128 : Word).toNat = 128 from rfl]
      omega)
    (e.read.field 288 24 (by decide))
    (by
      have := e.lined.1
      rw [BitVec.toNat_add, show (288 : Word).toNat = 288 from rfl]
      omega)
    (by
      rw [base]
      refine ⟨?_, e.depth.write⟩
      have := e.lined.1
      rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
      omega)
    (e.rows.read.field (24 * rest.length) 24 (by omega))
    (by have := e.lined.2; rw [place]; omega)
    (by
      have one := off (e.fixed.1.mono fr.off)
      have two := off e.depth.off
      have three := (off (e.fixed.2.mono fr.off)).field 0 8 (by decide)
      rw [show G.vm + 304 + BitVec.ofNat 64 0 = G.vm + 296 + word 8 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl] at three
      have rest := two.join three
      rw [← base] at rest
      exact one.join rest)
    (fun i lt => (off e.rows.off).field (24 * rest.length) 24 (by omega) i lt) self zero even
    ((fr.read e.fixed.1).trans e.header.1) (by rw [base]; exact st.1) st.2.2.1.1)
  obtain ⟨t, path, tpc, tsp, tg, tm, t10, t11, t12, t13, -⟩ := done
  refine ⟨t, path, ⟨tpc, tsp, tg⟩, t10, t11, t12, t13, ?_, ?_⟩
  · refine GoSpent.changed (a := ⟨f + word 136, d, 48⟩) (k := 136) (n := 8) fr ?_ deep (by decide)
      fun y mine r one => ?_
    · rw [tm, Execute.nippedAt, base]
      dsimp only
      rw [back]
      exact (Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _).trans
        (.store (off := 0) (width := 8) (.tail _ (.head _)) (by decide) (by simp) _ _)
    obtain rfl := List.mem_singleton.mp one
    by_contra! inside
    have bad := (e.depth.safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  rw [tm, Execute.nippedAt, base]
  exact Scan.read_eight _ _ _

/-- On an empty stack nipN returns an error and changes only its frame, 16 bytes
of argument slots and the heap. -/
def NipFails (G : Ground) (lib : Library) : Prop :=
  ∀ (d : Nat) (s : State) (out : State → Prop), Calls G d btcdRV64NipNBase s → 136 ≤ d →
    Items G [] s.mem → s.regs 10 = G.vm + 288 → s.regs 11 = 0 →
    G.H.charge 24 ≤ G.H.room s.mem →
    (∀ t, Back s t → GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 16)] (G.H.charge 24) s.mem t.mem →
      t.regs 13 ≠ 0 → Served G.p lib out t) → Served G.p lib out s

/-- What PopInt needs besides the stack. -/
structure PopCode (G : Ground) (lib : Library) : Prop where
  /-- PopInt. -/
  text : Linked G.p G.I G.start (btcdRV64StackPopIntBase, btcdRV64StackPopInt)
  /-- The removal of an item. -/
  nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The number parser. -/
  number : Linked G.p G.I G.start (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)
  /-- The conversion of errors. -/
  box : BoxCode G lib
  /-- The removal from an empty stack. -/
  none : NipFails G lib

/-- What PopInt returns: the number that the Script rule reads, or an error. The
other items stay on the stack. -/
def Popped (G : Ground) (items : List Item) (value err : Word) (heap : Memory) : Prop :=
  match items with
  | [] => err ≠ 0
  | x :: rest => match readNumber x.bytes with
    | .ok n => value = BitVec.ofInt 64 n ∧ err = 0 ∧ Items G rest heap
    | .error _ => err ≠ 0

/-- The result of the parser is the result of the Script rule. -/
theorem _root_.BtcLean.Impl.ISA.Parsed.popped {value err : Word} {heap : Memory}
    (h : Parsed 4 x.bytes value err)
    (st : Items G rest heap) : Popped G (x :: rest) value err heap := by
  unfold Parsed at h
  unfold Popped readNumber
  dsimp only
  cases eq : ScriptNum.read false 4 x.bytes with
  | none => rw [eq] at h; exact h
  | some n => rw [eq] at h; exact ⟨h.1, h.2, st⟩

namespace NumberPop

/-- PopInt hands an error of nipN on. -/
theorem popFailed {ra sp : Word} (image : Mapped btcdRV64StackPopIntBase btcdRV64StackPopInt m)
    (run : TextAccess p btcdRV64StackPopIntBase btcdRV64StackPopInt.size)
    (bad : r 13 ≠ 0) (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64StackPopIntBase + 38, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 11 = r 13 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64StackPopIntBase
      btcdRV64StackPopInt.size) := Need.some.mpr run
  rv_block image
  rw [ite_eq_right (by simpa using bad)]
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

end NumberPop

open NumberPop

/-- PopInt takes a number off the main stack. -/
theorem popInt (code : PopCode G lib) (c : Calls G d btcdRV64StackPopIntBase s) (deep : 184 ≤ d)
    (st : Items G items s.mem) (few : items.length ≤ G.rows) (self : s.regs 10 = G.vm + 288)
    (room : G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 8), (G.vm + 296, 8)]
        (G.H.charge 24) s.mem t.mem → Popped G items (t.regs 10) (t.regs 11) t.mem →
      Served G.p lib out t) : Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 48 := ⟨r 2 - word 48, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  have upper : r 2 + word 8 = f + word 56 := by rw [eq, BitVec.add_assoc]; rfl
  replace k : ∀ t : State, t.pc = r 1 → t.regs 2 = f + word 48 → t.regs 27 = G.g →
      GoSpent G.H (f + word 48) [(f + word 56, 8), (G.vm + 296, 8)] (G.H.charge 24) m t.mem →
      Popped G items (t.regs 10) (t.regs 11) t.mem → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [upper, eq]; exact spent) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 64 := by simpa using write.field 0 64 (by decide)
  have read' : Span G.p.readable f 64 := by simpa using read.field 0 64 (by decide)
  refine .block (ScriptNumber.openPop (code.text.now e.frame) code.text.1 eq
    (by rw [thread]; exact guard) (by rw [thread]; exact bound) write' align)
    fun ⟨_, r0, m0⟩ ⟨pc0, link0, sp0, g0, self0, zero0, mem0⟩ => ?_
  dsimp only at pc0 link0 sp0 g0 self0 zero0 mem0
  subst pc0
  have b0 : Body G f 136 48 8 [(G.vm + 296, 8)] m 0 [(0, r 1), (56, r 10)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) e (by decide) (by omega) rfl
      (by simp [home]) rfl rfl
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 8) (st := [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) e
      (by decide) (by omega) rfl rfl st
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using b0.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  have enter0 : Stage G ⟨f, 136, 48⟩ m0 := b0.stage.enter le_rfl (by dsimp only; omega)
  have calls : Calls G 136 btcdRV64NipNBase ⟨btcdRV64NipNBase, r0, m0⟩ :=
    ⟨rfl, by dsimp only; rw [link0]; decide, g0.trans thread, by dsimp only; rw [sp0]; exact enter0⟩
  cases items with
  | nil =>
    refine code.none 136 _ out calls le_rfl st0 (self0.trans self) zero0
      (by have := b0.spent.grown.room; dsimp only; omega)
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1⟩ spent bad => ?_
    dsimp only at pc1 sp1 g1 spent bad
    rw [link0] at pc1
    subst pc1
    rw [sp0] at spent
    have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide)
      (by decide)
    have fr1 := b1.stage.frame
    have back := b1.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (OpCheckSig.returns_arrive (popFailed (r := r1) (code.text.now fr1) code.text.1
      bad (sp1.trans sp0) back even load)) fun t ⟨pc, sp, g, err, mem⟩ =>
        k t pc sp (g.trans (g1.trans (g0.trans thread))) ?_ (by rw [err]; exact bad)
    rw [mem]
    simpa using b1.spent
  | cons x rest =>
    refine .block (nipSome code.nip calls le_rfl st0 (by simpa using few) (self0.trans self) zero0)
      fun ⟨_, r1, m1⟩ ⟨⟨pc1, sp1, g1⟩, ptr1, len1, cap1, fine1, spent, count⟩ => ?_
    dsimp only at pc1 sp1 g1 ptr1 len1 cap1 fine1 spent count
    rw [link0] at pc1
    subst pc1
    rw [sp0] at spent
    have wide : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m0 m1 :=
      spent.wider (by simp) le_rfl
    have b1 := b0.step wide rfl (by decide) (by decide)
    have st1 : Items G rest m1 :=
      b0.stage.popped (front := [x]) st0 wide (by dsimp only; omega) count
    have fr1 := b1.stage.frame
    have fixed : Span G.I (G.vm + 312) 1 := by
      have := e.fixed.2.field 8 1 (by decide)
      rwa [BitVec.add_assoc] at this
    have at_ : G.vm + 288 + 24 = G.vm + 312 := by rw [BitVec.add_assoc]; rfl
    refine .block (ScriptNumber.askNumber (r := r1) (pops := G.vm + 288) (flag := 0)
      (code.text.now fr1) code.text.1 (sp1.trans sp0) fine1
      ((b1.words.get (off := 56) rfl).trans self) read' align
      (by rw [at_]; exact e.read.2 312 (by decide))
      (by rw [at_]; exact (fr1.read fixed).trans e.header.2.2))
      fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, ptr2, len2, flag2, four2, mem2⟩ => ?_
    dsimp only at pc2 link2 sp2 g2 ptr2 len2 flag2 four2 mem2
    subst pc2 mem2
    have g2' : r2 27 = G.g := g2.trans (g1.trans (g0.trans thread))
    refine makeNumber (limit := 4) (d := 136) (x := x) code.number code.box
      ⟨rfl, by dsimp only; rw [link2]; decide, g2', by
        dsimp only
        rw [sp2]
        exact b1.stage.enter le_rfl (by dsimp only; omega)⟩ (by decide)
      (e.item b1.stage (Stage.peek st)) (ptr2.trans ptr1) (len2.trans len1)
      (by dsimp only; rw [flag2]; decide) four2 (by decide)
      (by have := b1.spent.grown.room; dsimp only; omega)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 value => ?_
    dsimp only at pc3 sp3 g3 spent3 value
    rw [link2] at pc3
    subst pc3
    rw [sp2] at spent3
    have b3 := b1.step (o := 8) (n := 8) (spent3.wider (by simp) le_rfl) rfl (by decide)
      (by decide)
    have st3 := b1.stage.same st1 spent3 (by dsimp only; omega)
    have fr3 := b3.stage.frame
    have back := b3.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (OpCheckSig.returns_arrive (ScriptNumber.leavePop (r := r3) (code.text.now fr3)
      code.text.1 (sp3.trans sp2) back even load)) fun t ⟨pc, sp, g, ten, eleven, mem⟩ =>
        k t pc sp (g.trans (g3.trans g2')) ?_ ?_
    · rw [mem]
      simpa using b3.spent
    rw [ten, eleven, mem]
    exact value.popped st3

end BtcLean.Impl.ISA.RV64
