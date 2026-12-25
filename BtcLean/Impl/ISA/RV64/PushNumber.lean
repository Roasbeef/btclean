import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.HandlerBody
import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.PushNumberLoop
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # btcd's RV64 push of a number

  Every numeric opcode of btcd calls PushInt with its result. This module
  states the call for any number that fits the register and for any stack below
  the array limit.

  Checked claims:
  * PushInt puts the minimal encoding of the number on top of the main stack.
  * It changes only the stack, its frame, two argument slots of its caller and
    a new buffer.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

/-- The state at the first instruction of a function that a handler calls. The
stack area above the stack pointer has 48 bytes. -/
structure Calls (G : Ground) (d : Nat) (base : Word) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = base
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The goroutine. -/
  thread : s.regs 27 = G.g
  /-- The stack area and the main stack. -/
  stage : Stage G ⟨s.regs 2, d, 48⟩ s.mem

/-- What PushInt needs besides the stack: its linked code, the byte type, the
write barrier switched off, and an allocator. -/
structure PushCode (G : Ground) (lib : Library) : Prop where
  /-- PushInt. -/
  text : Linked G.p G.I G.start (btcdRV64PushIntBase, btcdRV64PushInt)
  /-- The trampoline to the allocator. -/
  jump : Linked G.p G.I G.start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
  /-- The allocator. -/
  make : Linked G.p G.I G.start (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- The type of the buffer. -/
  type : Constant G.p G.I G.start (btcdRV64ByteTypeBase, btcdRV64ByteType)
  /-- The word of the write barrier is zero. -/
  barrier : DataAccess G.p.readable btcdRV64Barrier 4 ∧ Span G.I btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0
  /-- The library serves allocations. -/
  alloc : Allocates G.p lib G.H

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {p : Permissions}
  {m : Memory} {r : Nat → Word} {items : List Item} {n : Int} {d : Nat}

/-- The linked trampoline jumps to the allocator. -/
theorem makeSlice_jump
    (code : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline m)
    (ex : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ (∀ i, i ≠ 5 → i ≠ 31 → t.regs i = r i) ∧ t.mem = m) := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ _ => by simp [put, *], rfl⟩

namespace PushNumber

variable {f link : Word} {first : Memory} {cost : Nat} {l : List (Nat × Word)} {x : Item}
  {J : Word → Prop}

/-- The base of the frame as a part of the stack area. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.low {size args : Nat}
    (b : Body G f d size args first cost l m) :
    Span G.p.readable f (size + 48) ∧ Span G.p.writable f (size + 48) ∧ f.toNat % 8 = 0 :=
  ⟨b.stage.frame.held.base b.stage.frame.held.read,
    b.stage.frame.held.base b.stage.frame.held.write, b.stage.frame.aligned⟩

/-- PushInt appends its slice to the main stack. -/
theorem append {a : StackArea} (code : PushCode G lib) (e : Stage G a m)
    (st : Items G items m) (few : items.length < 1003) (stack : r 2 = f)
    (self : r 10 = G.vm + 288) :
    CheckedArrives G.p ⟨btcdRV64PushIntBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 226 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.mem = StackPush.write m G.vm G.main items.length (r 5) (r 6) (r 7)) := by
  have fr := e.frame
  obtain ⟨access, own, off0⟩ := code.barrier
  have main0 : G.main.toNat + 24 * 1003 ≤ 2 ^ 64 := e.rows.write.1
  have place := e.slot_in items.length few
  obtain ⟨lined, lined'⟩ := e.lined
  have engine := e.read.1
  have row : Span G.p.writable (StackPush.slot G.main items.length) 24 :=
    e.rows.write.field (24 * items.length) 24 (by omega)
  have base : G.vm + 288 + 8 = G.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have limit : G.vm + 288 + 16 = G.vm + 304 := by rw [BitVec.add_assoc]; rfl
  have header : NewEngine.SliceAt m (G.vm + 288) G.main (word items.length) (word 1003) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show G.vm + 288 + 0 = G.vm + 288 from BitVec.add_zero _]
      exact (fr.read e.fixed.1).trans e.header.1
    · rw [base]
      exact st.1
    rw [limit]
    exact (fr.read (by simpa using e.fixed.2.field 0 8 (by decide))).trans e.header.2.1
  have update : DataAccess G.p.writable (G.vm + 296) 8 := by
    refine ⟨?_, e.depth.write⟩
    rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
    omega
  have far : DisjointRead G.main (24 * 1003) btcdRV64Barrier 4 :=
    fun i hi => e.rows.apart _ (own.2 i hi)
  have far' : DisjointRead (StackPush.slot G.main items.length) 24 btcdRV64Barrier 4 :=
    ((Apart.of_reads (r := (btcdRV64Barrier, 4)) far).mono (slot_part few)).reads
  exact appendSlice (code.text.now fr) code.text.1 stack self e.read lined header few (by decide)
    update row (by rw [place]; omega) access ((fr.read own).trans off0)
    (fun i hi => e.depth.apart _ (own.2 i hi)) far'

/-- PushInt pushes the item that its registers describe and returns. -/
theorem finish {a : StackArea} (code : PushCode G lib) (e0 : Stage G a first)
    (b : Body G f d 120 16 first cost l m) (st : Items G items m) (few : items.length < 1003)
    (home : l.lookup 0 = some link) (inner : Avoids l 0 0 168 = true)
    (even : link &&& ~~~1 = link) (seen : x.At G.p (fun y => G.I y ∨ J y) m)
    (live : ∀ y, J y → G.H.live m y ∧ ¬G.H.live first y) (stack : r 2 = f) (thread : r 27 = G.g)
    (self : r 10 = G.vm + 288)
    (slice : r 5 = x.ptr ∧ r 6 = word x.bytes.length ∧ r 7 = word x.cap)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word 120 → t.regs 27 = G.g →
      GoSpent G.H (f + word 120) (spots G.vm G.main (f + word 128) 16) cost first t.mem →
      Pushed G items x.bytes first t.mem → Served G.p lib out t) :
    Served G.p lib out ⟨btcdRV64PushIntBase + 90, r, m⟩ := by
  have off : ∀ y, J y → Outside [(G.vm + 296, 8), (G.main, 24 * 1003)] y := by
    intro y mem r one
    have free := (live y mem).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact e0.depth.clear free
    exact e0.rows.clear free
  obtain ⟨spent, stacked⟩ := b.stage.push (slots := f + word 0) (n := 0) st few seen off
  refine .block (append code b.stage st few stack self) fun ⟨_, r1, m1⟩ ⟨pc, sp1, g1, mem⟩ => ?_
  dsimp only at pc sp1 g1 mem
  rw [slice.1, slice.2.1, slice.2.2] at mem
  subst pc mem
  have b1 := b.step spent inner (by decide) (by decide)
  have fr := b1.stage.frame
  have load := b1.words.get home
  rw [show f + word 0 = f from BitVec.add_zero _] at load
  refine .block (OpCheckSig.returns_arrive (leavePush (r := r1) (code.text.now fr) code.text.1 sp1
    load even (by simpa [word] using fr.load (off := 0) (by dsimp only; omega) rfl)))
    fun t ⟨pc, sp2, g2, mem⟩ => k t pc sp2 (g2.trans (g1.trans thread)) ?_ ?_
  · rw [mem]
    exact b1.spent
  rw [mem]
  exact ⟨J, x, fun y own => ⟨spent.grown.live y (live y own).1, (live y own).2⟩, rfl, stacked⟩

end PushNumber

open PushNumber

/-- PushInt pushes the encoding of a number on the main stack. -/
theorem pushInt (code : PushCode G lib) (c : Calls G d btcdRV64PushIntBase s) (deep : 120 ≤ d)
    (st : Items G items s.mem) (few : items.length < 1003) (self : s.regs 10 = G.vm + 288)
    (arg : s.regs 11 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63)
    (room : G.H.charge 9 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) (spots G.vm G.main (s.regs 2 + word 8) 16)
        (G.H.charge 9) s.mem t.mem → Pushed G items (encode n) s.mem t.mem →
      Served G.p lib out t) : Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self arg room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 120 := ⟨r 2 - word 120, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  have upper : r 2 + word 8 = f + word 128 := by rw [eq, BitVec.add_assoc]; rfl
  replace k : ∀ t : State, t.pc = r 1 → t.regs 2 = f + word 120 → t.regs 27 = G.g →
      GoSpent G.H (f + word 120) (spots G.vm G.main (f + word 128) 16) (G.H.charge 9) m t.mem →
      Pushed G items (encode n) m t.mem → Served G.p lib out t := fun t pc sp g spent push =>
    k t ⟨pc, sp.trans eq.symm, g.trans thread.symm⟩ (by rw [upper, eq]; exact spent) push
  obtain ⟨read, write, align⟩ := e.under deep rfl
  obtain ⟨guard, limit⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 144 := by simpa using write.field 0 144 (by decide)
  refine .block (openPush (code.text.now e.frame) code.text.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact limit) write' align) fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, arg0, mem0⟩ =>
      ?_
  dsimp only at pc0 sp0 g0 self0 arg0 mem0
  let frame0 : Segwit.Fields := [(0, 8, r 1), (0, 8, r 1), (128, 8, r 10)]
  have b0 : Body G f 0 120 16 m 0 [(0, r 1), (128, r 10)] m0 := by
    rw [mem0]
    exact Body.enter (st := frame0) e (by decide) deep rfl rfl rfl
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 16) (st := frame0) e (by decide) deep rfl rfl st
  have g0' := g0.trans thread
  by_cases zero : n = 0
  · subst zero
    rw [ite_eq_left (by rw [arg]; rfl)] at pc0
    subst pc0
    refine .block (emptySlice (code.text.now b0.stage.frame) code.text.1)
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self1, ptr1, len1, cap1, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 self1 ptr1 len1 cap1 mem1
    subst pc1 mem1
    refine finish (x := ⟨0, 0, []⟩) (J := fun _ => False) code e b0 st0 few rfl rfl even
      ⟨⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩ (fun _ h => h.elim) (sp1.trans sp0)
      (g1.trans g0') (self1.trans (self0.trans self)) ⟨ptr1, len1, cap1⟩
      fun t pc sp g spent push => k t pc sp g (spent.wider (fun _ h => h) (Nat.zero_le _)) ?_
    simpa using push
  have some : BitVec.ofInt 64 n ≠ 0 := fun none => zero (by
    have := congrArg BitVec.toInt none
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
    simpa using this)
  rw [ite_eq_right (by rw [arg]; exact some)] at pc0
  subst pc0
  refine .block (askBuffer (code.text.now b0.stage.frame) code.text.1 sp0 write' align)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, type1, len1, cap1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 type1 len1 cap1 mem1
  rw [arg0, arg, magnitude_word small] at mem1
  subst pc1
  let frame1 : Segwit.Fields := [(136, 8, BitVec.ofInt 64 n), (104, 8, BitVec.ofNat 64 n.natAbs)]
  have b1 : Body G f 0 120 16 m 0 [(0, r 1), (128, r 10), (136, BitVec.ofInt 64 n),
      (104, BitVec.ofNat 64 n.natAbs)] m1 := by
    rw [mem1]
    exact b0.puts (st := frame1) (by decide) rfl rfl
  have st1 : Items G items m1 := by
    rw [mem1]
    exact b0.puts_items (st := frame1) (by decide) rfl st0
  have fr1 := b1.stage.frame
  refine .block (makeSlice_jump (r := r1) (code.jump.now fr1) code.jump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, regs2, mem2⟩ => ?_
  dsimp only at pc2 regs2 mem2
  subst pc2 mem2
  refine code.alloc.run (cap := 9) (s := ⟨btcdRV64MakeSliceBase, r2, m2⟩) {
    pc := rfl
    loaded := code.make.now fr1
    even := by dsimp only; rw [regs2 1 (by decide) (by decide), link1]; decide
    type := ⟨(regs2 10 (by decide) (by decide)).trans type1, code.type.now fr1⟩
    read := code.type.1
    empty := (regs2 11 (by decide) (by decide)).trans len1
    size := ⟨(regs2 12 (by decide) (by decide)).trans cap1, by decide⟩ }
    (by
      have := b1.spent.grown.room
      dsimp only
      omega) fun ⟨_, r3, m3⟩ reply => ?_
  have pc3 : _ = r2 1 := reply.pc
  have sp3 : r3 2 = f := reply.stack.trans ((regs2 2 (by decide) (by decide)).trans sp1)
  have g3 : r3 27 = G.g :=
    reply.thread.trans ((regs2 27 (by decide) (by decide)).trans (g1.trans g0'))
  have sp2 : r2 2 = f := (regs2 2 (by decide) (by decide)).trans sp1
  rw [regs2 1 (by decide) (by decide), link1] at pc3
  subst pc3
  have look := reply.read
  have allow := reply.write
  have free := reply.fresh
  have live := reply.live
  have grown := reply.grown
  have kept := reply.kept
  dsimp only at look allow free live grown kept
  rw [sp2] at kept
  have call : GoSpent G.H f [(f + word 0, 0)] (G.H.charge 9) m2 m3 :=
    ⟨grown, fun x safe _ => kept x safe⟩
  have b2 := b1.step (o := 0) (n := 0) (call.wider (by simp [spots]) le_rfl) rfl (by decide)
    (by decide)
  have fr2 := b2.stage.frame
  have own := GoOwned.fresh fr1 look allow free live
  have apart : DisjointRead (r3 10) 9 f 144 := by
    have := (own.frame fr2 (off := 0) (l := 144) (by dsimp only; omega)).flip
    simpa [word] using this
  refine .block (fill (code.text.now fr2) code.text.1 sp3
    (by simpa using read.field 0 144 (by decide)) align rfl
    (b2.words.get (off := 104) rfl) (b2.words.get (off := 136) rfl) small zero allow look apart)
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, buf4, size4, len4, stored, writes⟩ => ?_
  dsimp only at pc4 sp4 g4 buf4 size4 len4 stored writes
  subst pc4
  have whole := call.fill free writes
  have b3 := b1.step (o := 0) (n := 0) (whole.wider (by simp [spots]) le_rfl) rfl (by decide)
    (by decide)
  have st3 := b1.stage.same st1 whole (by dsimp only; omega)
  have fr3 := b3.stage.frame
  refine .block (takeSlice (code.text.now fr3) code.text.1 sp4
    (by simpa using read.field 0 144 (by decide)) align buf4 size4 len4
    (b3.words.get (off := 128) rfl)) fun
      ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, self5, ptr5, len5, cap5, mem5⟩ => ?_
  dsimp only at pc5 sp5 g5 self5 ptr5 len5 cap5 mem5
  subst pc5 mem5
  have short := Spend.encode_few small
  rw [Nat.zero_add] at b3
  refine finish (x := ⟨r3 10, 9, encode n⟩) (J := fun y => (y - r3 10).toNat < 9) code e b3 st3 few
    rfl rfl even ⟨⟨by have := look.1; dsimp only; omega, fun i lt =>
      ⟨look.2 i (by dsimp only at lt; omega), .inr ?_⟩⟩, stored, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; decide⟩ (fun y inside => ?_) sp5 (g5.trans (g4.trans g3))
      (self5.trans self) ⟨ptr5, len5, cap5⟩ k
  · dsimp only at lt ⊢
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have at_ : r3 10 + BitVec.ofNat 64 (y - r3 10).toNat = y := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  constructor
  · have := live _ inside
    rw [at_] at this
    exact (GoSpent.store (rs := [(r3 10, 9)]) own (.head _) writes).grown.live y this
  intro old
  have := free _ inside
  rw [at_] at this
  exact this (b1.spent.grown.live y old)

end BtcLean.Impl.ISA.RV64
