import BtcLean.Impl.ISA.RV64.BoolPop
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigEnter

/-!
  # btcd's RV64 opcodeCheckSig on a stack without two items

  The opcode removes the public key and then the signature. Each removal may
  fail, and the opcode returns the error of the removal.

  Checked claims:
  * With fewer than two items on the stack the opcode returns an error.
  * It changes only its argument slots, the depth of the stack and the heap.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d : Nat} {p : Permissions} {m : Memory} {r : Nat → Word} {k : Word}

/-- opcodeCheckSig hands an error of either removal on. -/
theorem popFailed {ra sp : Word}
    (image : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (run : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (place : k = 72 ∨ k = 94) (bad : r 13 ≠ 0) (stack : r 2 = sp) (link : readLE m sp 8 = ra)
    (even : ra &&& ~~~1 = ra) (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigBase + k, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 1056 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 13 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p =>
      TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) := Need.some.mpr run
  rcases place with rfl | rfl
  all_goals
    rv_block image
    rw [ite_eq_left (by simpa using bad)]
    rv_block image
    rw [stack, link]
    exact ⟨read, even, rfl, trivial⟩

/-- With fewer than two items on the stack opcodeCheckSig returns an error. -/
theorem short (text : Linked G.p G.I G.start (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig))
    (nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)) (none : NipFails G lib)
    (c : Calls G d btcdRV64OpcodeCheckSigBase s) (deep : 1192 ≤ d) (st : Items G items s.mem)
    (few : items.length < 2) (self : s.regs 14 = G.vm) (room : G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 40), (G.vm + 296, 8)]
      (G.H.charge 24) s.mem t.mem → t.regs 10 ≠ 0 → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 1056 :=
    ⟨r 2 - word 1056, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  replace k : ∀ t : State, t.pc = r 1 → t.regs 2 = f + word 1056 → t.regs 27 = G.g →
      GoSpent G.H (f + word 1056) [(f + word (1056 + 8), 40), (G.vm + 296, 8)] (G.H.charge 24) m
        t.mem → t.regs 10 ≠ 0 → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [eq, BitVec.add_assoc]; exact spent) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 1104 := by simpa using write.field 0 1104 (by decide)
  have self1 : DataAccess G.p.readable G.vm 1 :=
    ⟨Nat.mod_one _, by simpa using e.read.field 0 1 (by decide)⟩
  have base : (f + word 1056).toNat = f.toNat + 1056 := by
    have := write.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have low : (f + 128).toNat = f.toNat + 128 := by
    have := write.1
    rw [BitVec.toNat_add, show (128 : Word).toNat = 128 from rfl]
    omega
  refine .block (Execute.enterCheckSig (text.now e.frame) text.1
    (Deletion.codeApart write' text.1.2) write' align eq
    (by rw [thread]; exact guard) (by
      have deep := e.frame.bound
      rw [thread, e.frame.read e.frame.guard.2.2, low]
      dsimp only at deep
      omega) self self1)
    fun ⟨_, r0, m0⟩ ⟨pc0, link0, sp0, g0, ten0, zero0, mem0⟩ => ?_
  dsimp only at pc0 link0 sp0 g0 ten0 zero0 mem0
  subst pc0
  have b0 : Body G f 136 1056 40 [(G.vm + 296, 8)] m 0 [(0, r 1), (720, G.vm + 288)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (1096, 8, G.vm), (720, 8, G.vm + 288)]) e (by decide)
      (by omega) rfl (by simp [home]) rfl rfl
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 40)
      (st := [(0, 8, r 1), (1096, 8, G.vm), (720, 8, G.vm + 288)]) e (by decide) (by omega) rfl
      rfl st
  have load (off : Nat) (fits : off + 8 ≤ 1056) (even : off % 8 = 0) :
      DataAccess G.p.readable (f + word off) 8 :=
    b0.stage.frame.load (off := off) (by dsimp only; omega) even
  -- An error of a removal ends the opcode.
  have fails {q : Word} {u : State} {cost : Nat} {l : List (Nat × Word)}
      (place : q = 72 ∨ q = 94) (pc : u.pc = btcdRV64OpcodeCheckSigBase + q)
      (sp : u.regs 2 = f) (g : u.regs 27 = G.g) (bad : u.regs 13 ≠ 0)
      (b : Body G f 136 1056 40 [(G.vm + 296, 8)] m cost l u.mem) (kept : l.lookup 0 = some (r 1))
      (le : cost ≤ G.H.charge 24) : Served G.p lib out u := by
    obtain ⟨_, ru, mu⟩ := u
    dsimp only at pc sp g bad b
    subst pc
    have back := b.words.get (off := 0) kept
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (OpCheckSig.returns_arrive (popFailed (r := ru) (text.now b.stage.frame) text.1
      place bad sp back even (by simpa [word] using load 0 (by decide) rfl)))
      fun t ⟨pc, sp, g1, err, mem⟩ => k t pc sp (g1.trans g) ?_ (by rw [err]; exact bad)
    rw [mem]
    exact (b.raise le).spent
  have calls {q : Word} {u : State} {cost : Nat} {l : List (Nat × Word)}
      (pc : u.pc = btcdRV64NipNBase) (link : u.regs 1 = btcdRV64OpcodeCheckSigBase + q)
      (place : q = 72 ∨ q = 94) (sp : u.regs 2 = f) (g : u.regs 27 = G.g)
      (b : Body G f 136 1056 40 [(G.vm + 296, 8)] m cost l u.mem) :
      Calls G 136 btcdRV64NipNBase u := by
    refine ⟨pc, ?_, g, ?_⟩
    · rw [link]
      rcases place with rfl | rfl <;> decide
    rw [sp]
    exact b.stage.enter le_rfl (by dsimp only; omega)
  have g1 := g0.trans thread
  have call0 := calls (u := ⟨btcdRV64NipNBase, r0, m0⟩) rfl link0 (.inl rfl) sp0 g1 b0
  cases items with
  | nil =>
    refine none 136 _ out call0 le_rfl st0 ten0 zero0
      (by have := b0.spent.grown.room; dsimp only; omega)
      fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent bad => ?_
    dsimp only at pc2 sp2 g2 spent bad
    rw [sp0] at spent
    exact fails (.inl rfl) (pc2.trans link0) (sp2.trans sp0) (g2.trans g1) bad
      (b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide) (by decide))
      rfl (by omega)
  | cons x rest =>
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using few)
    refine .block (nipSome nip call0 le_rfl st0 (by simp) ten0 zero0)
      fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, _, _, _, fine2, spent, count⟩ => ?_
    dsimp only at pc2 sp2 g2 fine2 spent count
    rw [link0] at pc2
    subst pc2
    rw [sp0] at spent
    have wide : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m0 m2 :=
      spent.wider (by simp) le_rfl
    have b1 := b0.step wide rfl (by decide) (by decide)
    have st1 : Items G [] m2 :=
      b0.stage.popped (front := [x]) st0 wide (by dsimp only; omega) count
    refine .block (Execute.callSignaturePop (r := r2) (vm := G.vm) (text.now b1.stage.frame)
      text.1 (Deletion.codeApart (by simpa using write'.field 0 1056 (by decide)) text.1.2)
      (by simpa using write'.field 0 1056 (by decide)) align (sp2.trans sp0) fine2
      (load 720 (by decide) rfl) (b1.words.get (off := 720) rfl))
      fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, ten3, zero3, mem3⟩ => ?_
    dsimp only at pc3 link3 sp3 g3 ten3 zero3 mem3
    subst pc3
    have b2 : Body G f 136 1056 40 [(G.vm + 296, 8)] m (0 + 0) [(0, r 1)] m3 := by
      rw [mem3]
      exact b1.puts (st := [(400, 8, r2 12), (368, 8, r2 11), (424, 8, r2 10)]) (by decide) rfl rfl
    have st2 : Items G [] m3 := by
      rw [mem3]
      exact b1.puts_items (st := [(400, 8, r2 12), (368, 8, r2 11), (424, 8, r2 10)]) (by decide)
        rfl st1
    have g4 := g3.trans (g2.trans g1)
    have call1 := calls (u := ⟨btcdRV64NipNBase, r3, m3⟩) rfl link3 (.inr rfl) sp3 g4 b2
    refine none 136 _ out call1 le_rfl st2 ten3 zero3
      (by have := b2.spent.grown.room; dsimp only; omega)
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g5⟩ spent bad => ?_
    dsimp only at pc4 sp4 g5 spent bad
    rw [sp3] at spent
    exact fails (.inr rfl) (pc4.trans link3) (sp4.trans sp3) (g5.trans g4) bad
      (b2.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide) (by decide))
      rfl (by omega)

end BtcLean.Impl.ISA.RV64.CheckSigLoop
