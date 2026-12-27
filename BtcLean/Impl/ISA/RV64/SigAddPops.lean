import BtcLean.Impl.ISA.RV64.CheckSigPopped
import BtcLean.Impl.ISA.RV64.NumberNip
import BtcLean.Impl.ISA.RV64.SigAddCode
import BtcLean.Impl.ISA.RV64.SigAddFrame

/-!
  # The three pops of btcd's RV64 opcodeCheckSigAdd

  The opcode removes the public key, a number and the signature from the main
  stack, and it saves the key and the number in its frame. Each removal may
  fail, and the opcode returns the error of the removal.

  Checked claims:
  * With three items and a number in the middle all removals succeed. The frame
    then holds the key, the number, the engine and the return address, and the
    signature is in registers.
  * For any other stack the opcode returns an error.
  * Only the frame, the argument slots, the depth of the stack and the heap
    change.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.CheckSigLoop (operands)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (readNumber)

set_option maxRecDepth 32768

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d : Nat}

/-- The words of the frame after the three removals. -/
abbrev savedWords (vm link num : Word) (key : Item) : List (Nat × Word) :=
  [(376, word key.cap), (360, word key.bytes.length), (400, key.ptr), (0, link), (1056, vm),
    (696, vm + 288), (384, num)]

/-- The state after the three removals. -/
structure Pops (G : Ground) (d : Nat) (first : State) (key sig : Item) (rest : List Item)
    (n : Int) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = sigAdd + 112
  /-- The stack pointer. -/
  stack : t.regs 2 = first.regs 2 - word 1016
  /-- The goroutine. -/
  thread : t.regs 27 = G.g
  /-- The registers hold the signature. -/
  slice : t.regs 10 = sig.ptr ∧ t.regs 11 = word sig.bytes.length ∧ t.regs 12 = word sig.cap
  /-- The last removal succeeded. -/
  fine : t.regs 13 = 0
  /-- The frame. -/
  body : Body G (first.regs 2 - word 1016) (d - 1016) 1016 40 [(G.vm + 296, 8)] first.mem
    (G.H.charge 24) (savedWords G.vm (first.regs 1) (BitVec.ofInt 64 n) key) t.mem
  /-- The other items. -/
  items : Items G rest t.mem

/-- The opcode removes its operands or returns an error. -/
theorem pops (text : Linked G.p G.I G.start addText) (code : PopCode G lib)
    (c : Calls G d sigAdd s) (deep : 1200 ≤ d) (st : Items G items s.mem)
    (few : items.length ≤ G.rows) (self : s.regs 14 = G.vm)
    (some : ∀ x y, readLE (puts s.mem (s.regs 2 - word 1016) [(0, 8, x), (0, 8, y)])
      (G.vm + 424) 8 ≠ 0)
    (room : G.H.charge 24 + G.H.charge 24 ≤ G.H.room s.mem)
    (refused : (items.length < 3 ∨ ∃ key num rest, items = key :: num :: rest ∧
        ∃ err, readNumber num.bytes = .error err) → ∀ t, Back s t →
      GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 40), (G.vm + 296, 8)]
        (G.H.charge 24 + G.H.charge 24) s.mem t.mem → t.regs 10 ≠ 0 → Served G.p lib out t)
    (k : ∀ key num sig rest n, items = key :: num :: sig :: rest → readNumber num.bytes = .ok n →
      ∀ t, Pops G d s key sig rest n t → Served G.p lib out t) : Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self some room refused
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 1016 :=
    ⟨r 2 - word 1016, (BitVec.sub_add_cancel _ _).symm⟩
  have down : r 2 - word 1016 = f := by rw [eq, BitVec.add_sub_cancel]
  rw [down] at some
  rw [eq] at e
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 1064 := write
  have read' : Span G.p.readable f 1064 := read
  have base : (f + word 1016).toNat = f.toNat + 1016 := by
    have := write.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have low : (f + 128).toNat = f.toNat + 128 := by
    have := write.1
    rw [BitVec.toNat_add, show (128 : Word).toNat = 128 from rfl]
    omega
  -- An error of a removal ends the opcode.
  have fails {q : Word} {i : Nat} {u : State} {cost : Nat} {l : List (Nat × Word)}
      (why : items.length < 3 ∨ ∃ key num rest, items = key :: num :: rest ∧
        ∃ err, readNumber num.bytes = .error err)
      (place : (q = 76 ∧ i = 13) ∨ (q = 94 ∧ i = 11) ∨ (q = 112 ∧ i = 13)) (pc : u.pc = sigAdd + q)
      (sp : u.regs 2 = f) (g : u.regs 27 = G.g) (bad : u.regs i ≠ 0)
      (b : Body G f (d - 1016) 1016 40 [(G.vm + 296, 8)] m cost l u.mem)
      (kept : l.lookup 0 = .some (r 1)) (le : cost ≤ G.H.charge 24 + G.H.charge 24) :
      Served G.p lib out u := by
    obtain ⟨_, ru, mu⟩ := u
    dsimp only at pc sp g bad b
    subst pc
    have back := b.words.get (off := 0) kept
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (OpCheckSig.returns_arrive (popFailed (r := ru) (text.now b.stage.frame) text.1
      place bad sp back even (by
        simpa [word] using b.stage.frame.load (off := 0) (by dsimp only; omega) rfl)))
      fun t ⟨pc, sp, g1, err, mem⟩ => refused why t ⟨pc, sp.trans eq.symm,
        g1.trans (g.trans thread.symm)⟩ ?_ (by rw [err]; exact bad)
    rw [mem, eq, BitVec.add_assoc]
    exact (b.raise le).spent
  have calls {q pc0 : Word} {u : State} {cost : Nat} {l : List (Nat × Word)}
      (pc : u.pc = pc0) (link : u.regs 1 = sigAdd + q) (place : q = 76 ∨ q = 94 ∨ q = 112)
      (sp : u.regs 2 = f) (g : u.regs 27 = G.g)
      (b : Body G f (d - 1016) 1016 40 [(G.vm + 296, 8)] m cost l u.mem) :
      Calls G (d - 1016) pc0 u := by
    refine ⟨pc, ?_, g, ?_⟩
    · rw [link]
      rcases place with rfl | rfl | rfl <;> decide
    rw [sp]
    exact b.stage.enter le_rfl (by dsimp only; omega)
  refine .block (openAdd (text.now e.frame) text.1 eq (by rw [thread]; exact guard) (by
      have deep := e.frame.bound
      rw [thread, e.frame.read e.frame.guard.2.2, low]
      dsimp only at deep
      omega) write' align self
    (Spend.rvSlot e.read e.lined.1 (by decide) (by decide) (by decide)) (some _ _))
    fun ⟨_, r0, m0⟩ ⟨pc0, link0, sp0, g0, ten0, zero0, mem0⟩ => ?_
  dsimp only at pc0 link0 sp0 g0 ten0 zero0 mem0
  subst pc0
  let frame0 : Segwit.Fields := [(0, 8, r 1), (0, 8, r 1), (1056, 8, G.vm), (696, 8, G.vm + 288)]
  have b0 : Body G f (d - 1016) 1016 40 [(G.vm + 296, 8)] m 0
      [(0, r 1), (1056, G.vm), (696, G.vm + 288)] m0 := by
    rw [mem0]
    exact Body.enter (st := frame0) e (by decide) (by omega) rfl (by simp [home]) rfl rfl
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 40) (st := frame0) e (by decide) (by omega) rfl rfl st
  have g1 := g0.trans thread
  have call0 := calls (u := ⟨btcdRV64NipNBase, r0, m0⟩) rfl link0 (.inl rfl) sp0 g1 b0
  match items, st0, few with
  | [], st0, _ =>
    refine code.none _ _ out call0 (by omega) st0 ten0 zero0
      (by have := b0.spent.grown.room; dsimp only; omega)
      fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent bad => ?_
    dsimp only at pc2 sp2 g2 spent bad
    rw [sp0] at spent
    exact fails (.inl (by decide)) (.inl ⟨rfl, rfl⟩) (pc2.trans link0) (sp2.trans sp0)
      (g2.trans g1) bad
      (b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide) (by decide))
      rfl (by omega)
  | key :: more, st0, few =>
  have few1 : more.length + 1 ≤ G.rows := few
  refine .block (nipSome code.nip call0 (by omega) st0 few1 ten0 zero0)
    fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, ptr2, len2, cap2, fine2, spent2, count2⟩ => ?_
  dsimp only at pc2 sp2 g2 ptr2 len2 cap2 fine2 spent2 count2
  rw [link0] at pc2
  subst pc2
  rw [sp0] at spent2
  have wide2 : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m0 m2 :=
    spent2.wider (by simp) le_rfl
  have b1 := b0.step wide2 rfl (by decide) (by decide)
  have st1 : Items G more m2 :=
    b0.stage.popped (front := [key]) st0 wide2 (by dsimp only; omega) count2
  refine .block (askCount (r := r2) (at_ := G.vm + 288) (text.now b1.stage.frame) text.1
    (sp2.trans sp0) fine2 read' write' align (b1.words.get (off := 696) rfl))
    fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, ten3, mem3⟩ => ?_
  dsimp only at pc3 link3 sp3 g3 ten3 mem3
  subst pc3
  rw [ptr2, len2, cap2] at mem3
  let frame3 : Segwit.Fields :=
    [(376, 8, word key.cap), (360, 8, word key.bytes.length), (400, 8, key.ptr)]
  have b2 : Body G f (d - 1016) 1016 40 [(G.vm + 296, 8)] m (0 + 0)
      [(376, word key.cap), (360, word key.bytes.length), (400, key.ptr), (0, r 1),
        (1056, G.vm), (696, G.vm + 288)] m3 := by
    rw [mem3]
    exact b1.puts (st := frame3) (by decide) rfl rfl
  have st2 : Items G more m3 := by
    rw [mem3]
    exact b1.puts_items (st := frame3) (by decide) rfl st1
  have g4 := g3.trans (g2.trans g1)
  refine popInt code (calls (u := ⟨btcdRV64StackPopIntBase, r3, m3⟩) rfl link3 (.inr (.inl rfl))
    sp3 g4 b2) (by omega) st2 (by omega) ten3
    (by have := b2.spent.grown.room; dsimp only; omega)
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g5⟩ spent4 popped => ?_
  dsimp only at pc4 sp4 g5 spent4 popped
  rw [link3] at pc4
  subst pc4
  rw [sp3] at spent4
  have b3 := b2.step (o := 8) (n := 8) spent4 rfl (by decide) (by decide)
  have sp5 := sp4.trans sp3
  have g6 := g5.trans g4
  match more, popped with
  | [], bad =>
    exact fails (.inl (by simp)) (.inr (.inl ⟨rfl, rfl⟩)) rfl sp5 g6 bad b3 rfl (by omega)
  | num :: last, popped =>
  unfold Popped at popped
  dsimp only at popped
  cases count : readNumber num.bytes with
  | error err =>
    rw [count] at popped
    exact fails (.inr ⟨key, num, last, rfl, err, count⟩) (.inr (.inl ⟨rfl, rfl⟩)) rfl sp5 g6 popped
      b3 rfl (by omega)
  | ok n =>
  rw [count] at popped
  obtain ⟨value, fine4, st4⟩ := popped
  refine .block (askSignature (r := r4) (at_ := G.vm + 288) (text.now b3.stage.frame) text.1
    sp5 fine4 read' write' align (b3.words.get (off := 696) rfl))
    fun ⟨_, r5, m5⟩ ⟨pc5, link5, sp6, g7, ten5, zero5, mem5⟩ => ?_
  dsimp only at pc5 link5 sp6 g7 ten5 zero5 mem5
  subst pc5
  rw [value] at mem5
  have b4 : Body G f (d - 1016) 1016 40 [(G.vm + 296, 8)] m (0 + 0 + G.H.charge 24)
      (savedWords G.vm (r 1) (BitVec.ofInt 64 n) key) m5 := by
    rw [mem5]
    exact b3.puts (st := [(384, 8, BitVec.ofInt 64 n)]) (by decide) rfl rfl
  have st5 : Items G last m5 := by
    rw [mem5]
    exact b3.puts_items (st := [(384, 8, BitVec.ofInt 64 n)]) (by decide) rfl st4
  have g8 := g7.trans g6
  have call5 := calls (u := ⟨btcdRV64NipNBase, r5, m5⟩) rfl link5 (.inr (.inr rfl)) sp6 g8 b4
  match last, st5, few1 with
  | [], st5, _ =>
    refine code.none _ _ out call5 (by omega) st5 ten5 zero5
      (by have := b4.spent.grown.room; dsimp only; omega)
      fun ⟨_, r6, m6⟩ ⟨pc6, sp7, g9⟩ spent bad => ?_
    dsimp only at pc6 sp7 g9 spent bad
    rw [sp6] at spent
    exact fails (.inl (by simp)) (.inr (.inr ⟨rfl, rfl⟩)) (pc6.trans link5) (sp7.trans sp6)
      (g9.trans g8) bad
      (b4.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide) (by decide))
      rfl (by omega)
  | sig :: rest, st5, few1 =>
  refine .block (nipSome code.nip call5 (by omega) st5 (by
    simp only [List.length_cons] at few1
    omega) ten5 zero5)
    fun ⟨_, r6, m6⟩ ⟨⟨pc6, sp7, g9⟩, ptr6, len6, cap6, fine6, spent6, count6⟩ => ?_
  dsimp only at pc6 sp7 g9 ptr6 len6 cap6 fine6 spent6 count6
  rw [sp6] at spent6
  have wide6 : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m5 m6 :=
    spent6.wider (by simp) le_rfl
  exact k key num sig rest n rfl count _ {
    pc := pc6.trans link5
    stack := (sp7.trans sp6).trans down.symm
    thread := g9.trans g8
    slice := ⟨ptr6, len6, cap6⟩
    fine := fine6
    body := by
      dsimp only
      rw [down]
      exact (b4.step wide6 rfl (by decide) (by decide)).raise (by omega)
    items := b4.stage.popped (front := [sig]) st5 wide6 (by dsimp only; omega) count6 }

end BtcLean.Impl.ISA.RV64.SigAdd
