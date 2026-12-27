import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.LoopAnswered
import BtcLean.Impl.ISA.RV64.CheckSigPublish
import BtcLean.Impl.ISA.RV64.HandlerCall
import BtcLean.Impl.ISA.RV64.OpCheckSigPush

/-!
  # The answer of btcd's RV64 opcodeCheckSig on the main stack

  In a tapscript the opcode knows the answer of the signature check at one of
  two places. For false it pushes an empty item. For true it first allocates one
  byte.

  Checked claims:
  * The opcode pushes the item of the answer and returns the nil error.
  * Only its argument slots, the main stack and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (bool_item)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (encodeBool)

set_option maxRecDepth 32768

/-- What the push of an answer needs besides the stack: the linked code, the type
of a byte, the write barrier switched off, and an allocator. -/
structure ByteCode (G : Ground) (lib : Library) (e : Nat) : Prop where
  /-- The opcode. -/
  text : Linked G.p G.I G.start (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig)
  /-- The trampoline to the allocator. -/
  jump : Linked G.p G.I G.start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- The allocator. -/
  make : Linked G.p G.I G.start (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- The type of one byte. -/
  type : Constant G.p G.I G.start (btcdRV64TrueTypeBase, btcdRV64TrueType)
  /-- The word of the write barrier is zero. -/
  barrier : DataAccess G.p.readable btcdRV64Barrier 4 ∧ Span G.I btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0
  /-- The library serves allocations. -/
  makes : GoType.Makes G.p lib G.H e

variable {G : Ground} {lib : Library} {s : State} {items : List Item} {d e cost : Nat}
  {f link : Word} {m first : Memory} {l : List (Nat × Word)} {a : StackArea}

/-- The free row of the main stack is ready for the stores. -/
private theorem rowReady (code : ByteCode G lib e) (st : Stage G a m) (loaded : Items G items m)
    (few : items.length < G.rows) :
    NewEngine.SliceAt m (G.vm + 288) G.main (word items.length) (word G.rows) ∧
      DataAccess G.p.writable (G.vm + 296) 8 ∧
      Span G.p.writable (StackPush.slot G.main items.length) 24 ∧
      (StackPush.slot G.main items.length).toNat % 8 = 0 ∧
      readLE m btcdRV64Barrier 4 = 0 ∧ DisjointRead (G.vm + 296) 8 btcdRV64Barrier 4 ∧
      DisjointRead (StackPush.slot G.main items.length) 24 btcdRV64Barrier 4 := by
  have fr := st.frame
  obtain ⟨-, own, off0⟩ := code.barrier
  have main0 : G.main.toNat + 24 * G.rows ≤ 2 ^ 64 := st.rows.write.1
  have place := st.slot_in items.length few
  obtain ⟨lined, lined'⟩ := st.lined
  have engine := st.read.1
  have base : G.vm + 288 + 8 = G.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have limit : G.vm + 288 + 16 = G.vm + 304 := by rw [BitVec.add_assoc]; rfl
  have far : DisjointRead G.main (24 * G.rows) btcdRV64Barrier 4 :=
    fun i hi => st.rows.apart _ (own.2 i hi)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, st.depth.write⟩, st.rows.write.field (24 * items.length) 24 (by omega),
    by rw [place]; omega, (fr.read own).trans off0, fun i hi => st.depth.apart _ (own.2 i hi),
    ((Apart.of_reads (r := (btcdRV64Barrier, 4)) far).mono (slot_part few st.wide.2)).reads⟩
  · rw [show G.vm + 288 + 0 = G.vm + 288 from BitVec.add_zero _]
    exact (fr.read st.fixed.1).trans st.header.1
  · rw [base]
    exact loaded.1
  · rw [limit]
    exact (fr.read (by simpa using st.fixed.2.field 0 8 (by decide))).trans st.header.2.1
  rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
  omega

/-- The end of the opcode after the answer `bit`. The words of the list are still
in the frame. -/
def Published (G : Ground) (f link : Word) (d cost : Nat) (l : List (Nat × Word))
    (items : List Item) (bit : Bool) (m : Memory) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = f + word 1056 ∧ t.regs 27 = G.g ∧ t.regs 10 = 0 ∧
    Body G f d 1056 40 (home G) m cost l t.mem ∧ Pushed G items (encodeBool bit) m t.mem

/-- The answer false pushes an empty item. -/
theorem pushFalse (code : ByteCode G lib e) (b : Body G f d 1056 40 (home G) s.mem 0 l s.mem)
    (loaded : Items G items s.mem) (few : items.length < G.rows) (saved : l.lookup 0 = some link)
    (inner : Avoids l 0 0 1104 = true) (even : link &&& ~~~1 = link)
    (pc : s.pc = btcdRV64OpcodeCheckSigBase + 684) (stack : s.regs 2 = f)
    (thread : s.regs 27 = G.g) (self : s.regs 16 = G.vm) :
    Served G.p lib (Published G f link d 0 l items false s.mem) s := by
  have fr := b.stage.frame
  obtain ⟨header, update, row, lined, off, gap, gap'⟩ := rowReady code b.stage loaded few
  refine .block (from_pc pc (appendEmpty (code.text.now fr) code.text.1 self b.stage.read
    b.stage.lined.1 header few (b.stage.wide.2.trans (by decide)) update row lined code.barrier.1
    off gap gap'))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, ptr, mem⟩ => ?_
  dsimp only at pc1 sp1 g1 mem
  obtain ⟨spent, stacked⟩ := b.stage.push (x := ⟨ptr, 0, []⟩) (J := fun _ => False)
    (slots := f + word 0) (n := 0) loaded few
    ⟨⟨by simpa using ptr.isLt.le, by simp⟩, by simp, by simp, by simp, by simp⟩ fun _ h => h.elim
  change GoSpent G.H f _ 0 s.mem (StackPush.write s.mem G.vm G.main items.length ptr 0 0) at spent
  change Loop.Stacked G.p _ (StackPush.write s.mem G.vm G.main items.length ptr 0 0) _ _ _ _
    at stacked
  subst pc1
  rw [← mem] at spent stacked
  have b1 := b.step spent inner (by decide) (by decide)
  have load := b1.words.get saved
  rw [show f + word 0 = f from BitVec.add_zero _] at load
  refine .block (OpCheckSig.returns_arrive (leaveEmpty (r := r1)
    (code.text.now b1.stage.frame) code.text.1 (sp1.trans stack) load even
    (by simpa [word] using b1.stage.frame.load (off := 0) (by dsimp only; omega) rfl)))
    fun t ⟨pc, sp2, g2, nil, mem2⟩ => .done ⟨pc, sp2, g2.trans (g1.trans thread), nil, ?_, ?_⟩
  · rw [mem2]
    exact b1
  rw [mem2]
  exact ⟨fun _ => False, _, fun _ h => h.elim, rfl, stacked⟩

/-- The answer true pushes one byte. -/
theorem pushTrue (code : ByteCode G lib e) (b : Body G f d 1056 40 (home G) s.mem 0 l s.mem)
    (loaded : Items G items s.mem) (few : items.length < G.rows) (saved : l.lookup 0 = some link)
    (engine : l.lookup 1096 = some G.vm) (inner : Avoids l 8 8 1104 = true)
    (even : link &&& ~~~1 = link) (pc : s.pc = btcdRV64OpcodeCheckSigBase + 2054)
    (stack : s.regs 2 = f) (thread : s.regs 27 = G.g) (yes : s.regs 10 &&& 0xff = 1)
    (deep : e ≤ d) (room : G.H.charge 1 ≤ G.H.room s.mem) :
    Served G.p lib (Published G f link d (G.H.charge 1) l items true s.mem) s := by
  have fr := b.stage.frame
  have image := code.text.now fr
  refine .block (from_pc pc (OpCheckSig.testTrue (r := s.regs) image code.text.1 yes))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1 mem1
  refine .block (Execute.proofObject (r := r1) image code.text.1 (code.jump.now fr) code.jump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, arg2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 arg2 mem2
  subst pc2 mem2
  have sp3 : r2 2 = f := sp2.trans (sp1.trans stack)
  have g3 : r2 27 = G.g := g2.trans (g1.trans thread)
  have enter : GoEnter G.p G.H e 16 btcdRV64NewObjectBase btcdRV64NewObject G.I G.start
      ⟨btcdRV64NewObjectBase, r2, s.mem⟩ := {
    pc := rfl
    loaded := code.make.now fr
    even := by dsimp only; rw [link2]; decide
    frame := by
      dsimp only
      rw [sp3, g3]
      exact fr.enter deep (by dsimp only; omega) }
  refine (code.makes .one _ _ _ enter arg2 (code.type.now fr) code.type.1 room).run
    fun ⟨_, r4, m4⟩ ⟨⟨pc4, sp4, g4⟩, _, look, allow, free, live, _, made⟩ => ?_
  dsimp only at pc4 sp4 g4 look allow free live made
  rw [link2] at pc4
  rw [sp3] at sp4 made
  subst pc4
  have own := GoOwned.fresh fr look allow free live
  have call : GoSpent G.H f [(f + word 8, 8)] (G.H.charge 1) s.mem m4 := ⟨made.grown, made.kept⟩
  have b4 := b.step (o := 8) (n := 8) (call.wider (by simp) le_rfl) inner (by decide) (by decide)
  have fr4 := b4.stage.frame
  have seat : DataAccess G.p.readable (f + 1096) 8 :=
    fr4.load (off := 1096) (by dsimp only; omega) rfl
  refine .block (Execute.proofByte (r := r4) (code.text.now fr4) code.text.1
    (Deletion.codeApart allow code.text.1.2) ⟨Nat.mod_one _, allow⟩ (by rw [sp4]; exact seat)
    (by
      rw [sp4]
      exact (own.frame fr4 (off := 1096) (l := 8) (by dsimp only; omega)).flip))
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, ptr5, len5, vm5, mem5⟩ => ?_
  dsimp only at pc5 sp5 g5 ptr5 len5 vm5 mem5
  subst pc5
  rw [sp4, show f + 1096 = f + word 1096 from rfl, b4.words.get engine] at vm5
  have writes : Changes [(r4 10, 1)] m4 m5 := by
    rw [mem5]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  have whole := call.fill free writes
  have b5 := b.step (o := 8) (n := 8) (whole.wider (by simp) le_rfl) inner (by decide)
    (by decide)
  have loaded5 := b.stage.same loaded whole (by dsimp only; omega)
  have fr5 := b5.stage.frame
  have zero : r4 10 + word 0 = r4 10 := BitVec.add_zero _
  have free0 : ¬G.H.live s.mem (r4 10) := by simpa only [zero] using free 0 (by decide)
  have live0 : G.H.live m5 (r4 10) := by
    have view := (G.H.view m4 m5 fun x mine =>
      GoHeap.free_spare free writes x (G.H.self s.mem x mine)).1
    rw [view]
    simpa only [zero] using live 0 (by decide)
  obtain ⟨J, x, fresh, eq, seen⟩ := bool_item (I := G.I) (H := G.H) (m := s.mem) (heap := m5)
    (ptr := r4 10) (bit := true) ⟨look, by rw [mem5]; simp [storeLE], free0, live0⟩
  have off : ∀ y, J y → Outside [(G.vm + 296, 8), (G.main, 24 * G.rows)] y := by
    intro y mem r one
    have free := (fresh y mem).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact b.stage.depth.clear free
    exact b.stage.rows.clear free
  obtain ⟨header, update, row, lined, off0, gap, gap'⟩ := rowReady code b5.stage loaded5 few
  refine .block (appendTrue (r := r5) (code.text.now fr5) code.text.1 vm5 b.stage.read
    b.stage.lined.1 header few (b.stage.wide.2.trans (by decide)) update row lined code.barrier.1
    off0 gap gap')
    fun ⟨_, r6, m6⟩ ⟨pc6, sp6, g6, mem6⟩ => ?_
  dsimp only at pc6 sp6 g6 mem6
  subst pc6
  rw [ptr5, len5] at mem6
  obtain ⟨spent, stacked⟩ := b5.stage.push (slots := f + word 0) (n := 0) loaded5 few seen off
  subst eq
  change GoSpent G.H f _ 0 m5 (StackPush.write m5 G.vm G.main items.length (r4 10) 1 1) at spent
  change Loop.Stacked G.p _ (StackPush.write m5 G.vm G.main items.length (r4 10) 1 1) _ _ _ _
    at stacked
  rw [← mem6] at spent stacked
  have free' : Avoids l 0 0 1104 = true := by
    simp only [Avoids, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
      at inner ⊢
    exact fun r one => ⟨.inr (by omega), (inner r one).2⟩
  have b6 := b5.step spent free' (by decide) (by decide)
  have load := b6.words.get saved
  rw [show f + word 0 = f from BitVec.add_zero _] at load
  refine .block (OpCheckSig.returns_arrive (Execute.leaveCheckSig (r := r6)
    (code.text.now b6.stage.frame) code.text.1 (sp6.trans (sp5.trans sp4)) load even
    (by simpa [word] using b6.stage.frame.load (off := 0) (by dsimp only; omega) rfl)))
    fun t ⟨pc, sp7, g7, mem7, nil, _⟩ => .done ⟨pc, sp7,
      g7.trans (g6.trans (g5.trans (g4.trans g3))), nil, ?_, ?_⟩
  · rw [mem7]
    exact b6.raise (by omega)
  rw [mem7]
  exact ⟨J, _, fun y own => ⟨spent.grown.live y (fresh y own).1, (fresh y own).2⟩, rfl, stacked⟩

end BtcLean.Impl.ISA.RV64.CheckSigLoop
