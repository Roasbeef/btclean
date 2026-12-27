import BtcLean.Impl.ISA.RV64.CheckSigShort
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave
import BtcLean.Impl.ISA.RV64.MethodRuns
import BtcLean.Impl.ISA.RV64.OpTapscriptFrame

/-!
  # The two pops of btcd's RV64 opcodeCheckSig

  The opcode removes the public key and then the signature from the main stack.
  It saves both slices in its frame.

  Checked claims:
  * With two items on the stack both removals succeed. The frame then holds both
    slices, the engine and the return address, and the signature is in
    registers.
  * Only the frame, the argument slots and the depth of the stack change.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {G : Ground} {s : State} {key sig : Item} {rest : List Item} {d : Nat}

/-- The two slices and the engine as the operands of the opcode. -/
abbrev operands (vm : Word) (key sig : Item) : OpTapscript.Operands :=
  ⟨key.ptr, word key.cap, sig.ptr, word sig.cap, vm⟩

/-- The words of the frame after both removals. -/
abbrev savedWords (vm link : Word) (key sig : Item) : List (Nat × Word) :=
  [(0, link), (1096, vm), (360, word sig.bytes.length), (376, word sig.cap), (416, sig.ptr),
    (400, word key.cap), (368, word key.bytes.length), (424, key.ptr)]

/-- With two items on the stack both removals succeed. -/
theorem popped (text : Linked G.p G.I G.start (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig))
    (nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN))
    (c : Calls G d btcdRV64OpcodeCheckSigBase s) (deep : 1192 ≤ d)
    (st : Items G (key :: sig :: rest) s.mem) (few : rest.length + 2 ≤ G.rows)
    (self : s.regs 14 = G.vm) :
    CheckedArrives G.p s (fun t => t.pc = btcdRV64OpcodeCheckSigBase + 108 ∧
      t.regs 2 = s.regs 2 - word 1056 ∧ t.regs 27 = G.g ∧
      OpTapscript.Loaded (operands G.vm key sig) sig.bytes t.regs ∧
      Body G (s.regs 2 - word 1056) (d - 1056) 1056 40 [(G.vm + 296, 8)] s.mem 0
        (savedWords G.vm (s.regs 1) key sig) t.mem ∧ Items G rest t.mem) := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self ⊢
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 1056 :=
    ⟨r 2 - word 1056, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  rw [show r 2 - word 1056 = f by rw [eq, BitVec.add_sub_cancel]]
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
  refine Method.arrives_bind (Execute.enterCheckSig (text.now e.frame) text.1
    (Deletion.codeApart write' text.1.2) write' align eq
    (by rw [thread]; exact guard) (by
      have deep := e.frame.bound
      rw [thread, e.frame.read e.frame.guard.2.2, low]
      dsimp only at deep
      omega) self self1)
    fun ⟨_, r0, m0⟩ ⟨pc0, link0, sp0, g0, ten0, zero0, mem0⟩ => ?_
  dsimp only at pc0 link0 sp0 g0 ten0 zero0 mem0
  subst pc0
  have b0 : Body G f (d - 1056) 1056 40 [(G.vm + 296, 8)] m 0
      [(0, r 1), (1096, G.vm), (720, G.vm + 288)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (1096, 8, G.vm), (720, 8, G.vm + 288)]) e (by decide)
      (by omega) rfl (by simp [home]) rfl rfl
  have st0 : Items G (key :: sig :: rest) m0 := by
    rw [mem0]
    exact Body.enter_items (args := 40)
      (st := [(0, 8, r 1), (1096, 8, G.vm), (720, 8, G.vm + 288)]) e (by decide) (by omega) rfl
      rfl st
  have load (off : Nat) (fits : off + 8 ≤ 1104) (even : off % 8 = 0) :
      DataAccess G.p.readable (f + word off) 8 :=
    b0.stage.frame.load (off := off) (by dsimp only; omega) even
  have calls {q : Word} {u : State} {cost : Nat} {l : List (Nat × Word)}
      (pc : u.pc = btcdRV64NipNBase) (link : u.regs 1 = btcdRV64OpcodeCheckSigBase + q)
      (place : q = 72 ∨ q = 94) (sp : u.regs 2 = f) (g : u.regs 27 = G.g)
      (b : Body G f (d - 1056) 1056 40 [(G.vm + 296, 8)] m cost l u.mem) :
      Calls G (d - 1056) btcdRV64NipNBase u := by
    refine ⟨pc, ?_, g, ?_⟩
    · rw [link]
      rcases place with rfl | rfl <;> decide
    rw [sp]
    exact b.stage.enter le_rfl (by dsimp only; omega)
  have g1 := g0.trans thread
  have call0 := calls (u := ⟨btcdRV64NipNBase, r0, m0⟩) rfl link0 (.inl rfl) sp0 g1 b0
  refine Method.arrives_bind (nipSome nip call0 (by omega) st0
    (by rw [List.length_cons]; omega) ten0 zero0)
    fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, ptr2, len2, cap2, fine2, spent2, count2⟩ => ?_
  dsimp only at pc2 sp2 g2 ptr2 len2 cap2 fine2 spent2 count2
  rw [link0] at pc2
  subst pc2
  rw [sp0] at spent2
  have wide2 : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m0 m2 :=
    spent2.wider (by simp) le_rfl
  have b1 := b0.step wide2 rfl (by decide) (by decide)
  have st1 : Items G (sig :: rest) m2 :=
    b0.stage.popped (front := [key]) st0 wide2 (by dsimp only; omega) count2
  refine Method.arrives_bind (Execute.callSignaturePop (r := r2) (vm := G.vm)
    (text.now b1.stage.frame) text.1
    (Deletion.codeApart (by simpa using write'.field 0 1056 (by decide)) text.1.2)
    (by simpa using write'.field 0 1056 (by decide)) align (sp2.trans sp0) fine2
    (load 720 (by decide) rfl) (b1.words.get (off := 720) rfl))
    fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, ten3, zero3, mem3⟩ => ?_
  dsimp only at pc3 link3 sp3 g3 ten3 zero3 mem3
  subst pc3
  rw [ptr2, len2, cap2] at mem3
  have b2 : Body G f (d - 1056) 1056 40 [(G.vm + 296, 8)] m (0 + 0)
      [(0, r 1), (1096, G.vm), (400, word key.cap), (368, word key.bytes.length),
        (424, key.ptr)] m3 := by
    rw [mem3]
    exact b1.puts (st := [(400, 8, word key.cap), (368, 8, word key.bytes.length),
      (424, 8, key.ptr)]) (by decide) rfl rfl
  have st2 : Items G (sig :: rest) m3 := by
    rw [mem3]
    exact b1.puts_items (st := [(400, 8, word key.cap), (368, 8, word key.bytes.length),
      (424, 8, key.ptr)]) (by decide) rfl st1
  have g4 := g3.trans (g2.trans g1)
  have call1 := calls (u := ⟨btcdRV64NipNBase, r3, m3⟩) rfl link3 (.inr rfl) sp3 g4 b2
  refine Method.arrives_bind (nipSome nip call1 (by omega) st2 (by omega) ten3 zero3)
    fun ⟨_, r4, m4⟩ ⟨⟨pc4, sp4, g5⟩, ptr4, len4, cap4, fine4, spent4, count4⟩ => ?_
  dsimp only at pc4 sp4 g5 ptr4 len4 cap4 fine4 spent4 count4
  rw [link3] at pc4
  subst pc4
  rw [sp3] at spent4
  have wide4 : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m3 m4 :=
    spent4.wider (by simp) le_rfl
  have b3 := b2.step wide4 rfl (by decide) (by decide)
  have st3 : Items G rest m4 :=
    b2.stage.popped (front := [sig]) st2 wide4 (by dsimp only; omega) count4
  refine Method.arrives_bind (Execute.saveSignature (r := r4) (vm := G.vm)
    (text.now b3.stage.frame) text.1
    (Deletion.codeApart (by simpa using write'.field 0 1056 (by decide)) text.1.2)
    (by simpa using write'.field 0 1056 (by decide)) align (sp4.trans sp3) fine4
    (load 1096 (by decide) rfl) (b3.words.get (off := 1096) rfl))
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g6, vm5, ptr5, len5, cap5, mem5⟩ => ?_
  dsimp only at pc5 sp5 g6 vm5 ptr5 len5 cap5 mem5
  rw [ptr4, len4, cap4] at mem5
  refine ⟨_, .refl, pc5, sp5, g6.trans (g5.trans g4), ⟨ptr5.trans ptr4, len5.trans len4,
    cap5.trans cap4, vm5⟩, ?_, ?_⟩
  · rw [mem5]
    exact b3.puts (st := [(376, 8, word sig.cap), (416, 8, sig.ptr),
      (360, 8, word sig.bytes.length)]) (by decide) rfl rfl
  rw [mem5]
  exact b3.puts_items (st := [(376, 8, word sig.cap), (416, 8, sig.ptr),
    (360, 8, word sig.bytes.length)]) (by decide) rfl st3

end BtcLean.Impl.ISA.RV64.CheckSigLoop
