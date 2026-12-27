import BtcLean.Impl.ISA.RV64.LoopBlockFrame
import BtcLean.Impl.ISA.RV64.LoopPushCode

/-!
  # The data pushes on RV64

  The opcodes from OP_0 to OP_PUSHDATA4 push the bytes that the tokenizer read.
  btcd stores a slice that points into the script.

  Checked claim: the dispatcher does what the Script rule says for these 79
  opcodes. The opcode table, the code of the dispatcher and a write barrier that
  is off are the only premises about btcd.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Ground Items Stage ground home slot_part)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Opcode)

set_option maxRecDepth 100000

/-- The write barrier of the garbage collector is off. -/
def BarrierOff (p : Permissions) (I : Word → Prop) (m : Memory) : Prop :=
  DataAccess p.readable btcdRV64Barrier 4 ∧ Span I btcdRV64Barrier 4 ∧
    readLE m btcdRV64Barrier 4 = 0

variable {G : Ground} {a : StackArea} {m : Memory} {items : List Item} {j : Job} {lib : Library}
  {op : UInt8}

/-- The main stack is ready for one more item. -/
theorem pushSpot (e : Stage G a m) (st : Items G items m) (few : items.length < G.rows)
    (barrier : BarrierOff G.p G.I G.start) :
    PushSpot G.p m G.vm G.main items.length G.rows := by
  have fr := e.frame
  obtain ⟨access, own, off⟩ := barrier
  have place := e.slot_in items.length few
  have rows : G.main.toNat + 24 * G.rows ≤ 2 ^ 64 := e.rows.write.1
  have engine := e.read.1
  have base : G.vm + 288 + 8 = G.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have limit : G.vm + 288 + 16 = G.vm + 304 := by rw [BitVec.add_assoc]; rfl
  have far : DisjointRead G.main (24 * G.rows) btcdRV64Barrier 4 :=
    fun i hi => e.rows.apart _ (own.2 i hi)
  exact {
    engine := e.read
    lined := e.lined.1
    header := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show G.vm + 288 + 0 = G.vm + 288 from BitVec.add_zero _]
        exact (fr.read e.fixed.1).trans e.header.1
      · rw [base]
        exact st.1
      rw [limit]
      exact (fr.read (by simpa using e.fixed.2.field 0 8 (by decide))).trans e.header.2.1
    space := few
    small := by have := e.wide.2; omega
    update := by
      refine ⟨?_, e.depth.write⟩
      have := e.lined.1
      rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
      omega
    write := e.rows.write.field (24 * items.length) 24 (by omega)
    align := by
      have := e.lined.2
      omega
    flag := access
    off := (fr.read own).trans off
    depthFlag := fun i hi => e.depth.apart _ (own.2 i hi)
    rowFlag := ((Apart.of_reads (r := (btcdRV64Barrier, 4)) far).mono
      (slot_part few e.wide.2)).reads }

private theorem data_table : ∀ i : Fin 79, leaf (UInt8.ofNat i) = 94 ∧
    Opcode.ofByte (UInt8.ofNat i) = .pushData ∧
    (landing (UInt8.ofNat i)).2.lookup 6 = some (wide (UInt8.ofNat i)) := by decide +kernel

/-- The opcodes of the data pushes. The switch leaves the opcode in register 6. -/
theorem data_opcode (small : op.toNat ≤ 78) : leaf op = 94 ∧
    Opcode.ofByte op = .pushData ∧ (landing op).2.lookup 6 = some (wide op) := by
  have := data_table ⟨op.toNat, by omega⟩
  rwa [UInt8.ofNat_toNat] at this

/-- A data push puts its bytes on the main stack. -/
theorem data_rule (ctx : Context) (small : op.toNat ≤ 78) :
    OnStack ctx op fun data stack => .ok (data :: stack) := by
  rw [OnStack, (data_opcode small).2.1]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- The block of the data pushes takes the first copy of the code for OP_0. -/
theorem data_fork {p : Permissions} {r : Nat → Word} {sp : Word}
    (image : Text.Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (run : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (stack : r 2 = sp) (write : Span p.writable sp 152) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 94, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word (if r 6 = 0 then 100 else 242) ∧ t.regs = r ∧
        t.mem = Segwit.puts m sp [(112, 8, r 10)]) := by
  refine region_enter (isa_region btcdRV64DispatchOpcode 94 6).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  refine ⟨_, .refl, ?_, rfl, rfl⟩
  by_cases zero : r 6 = 0
  · rw [ite_eq_left zero, ite_eq_right (by simpa using zero)]
    rfl
  · rw [ite_eq_right zero, ite_eq_left (by simpa using zero)]
    rfl

/-- The dispatcher pushes the bytes of a data push. -/
theorem dispatch_data (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (barrier : ∀ I m, j.extra I m → BarrierOff j.p I m) (small : op.toNat ≤ 78) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  refine dispatch_inline known (data_opcode small).1 ?_
  rintro v ⟨_, r, m⟩ rfl h
  obtain ⟨pc, sp, g, regs, given⟩ := h
  dsimp only at pc sp g regs given
  subst pc
  have b := open_frame given
  obtain ⟨items, eq, stack, few⟩ := given.items
  have one : adds v.op = 1 := ite_eq_left ⟨by omega, fun e => by rw [e] at small; simp at small⟩
  change items.length + adds v.op ≤ j.pl.rows at few
  have few : items.length < j.pl.rows := by omega
  have code := (known _ _ given.extra).code
  have off := barrier _ _ given.extra
  obtain ⟨self, _, ptr, len, cap⟩ := regs.same (by rintro e; rw [e] at small; simp at small)
    (by rintro e; rw [e] at small; simp at small)
  have low := b.low
  refine .block (data_fork code.2.2 code.1 sp low.2.1 low.2.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, regs1, mem1⟩ => ?_
  dsimp only at pc1 regs1 mem1
  subst pc1 regs1
  let kept : Segwit.Fields := [(112, 8, r1 10)]
  have b1 := b.puts (st := kept) (q := [(0, readLE m (v.a.sp - word 104) 8)]) (by decide) rfl rfl
  have stack1 := b.puts_items (st := kept) (by decide) rfl stack
  rw [← mem1] at b1 stack1
  have spot := pushSpot b1.stage stack1 few off
  have six : r1 6 = wide v.op := by
    obtain ⟨q, _, all⟩ := regs
    rw [all 6 (by decide), settled, (data_opcode small).2.2]
    rfl
  by_cases zero : r1 6 = 0
  · have none : v.op = 0 := by
      have := congrArg BitVec.toNat (six.symm.trans zero)
      have byte := v.op.toNat_lt
      rw [wide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simp; omega)] at this
      exact UInt8.toNat_inj.mp (by simpa using this)
    rw [ite_eq_left zero]
    refine .block (pushEmpty (code.now b1.stage.frame) code.1 self spot)
      fun t ⟨pc2, sp2, g2, nil, mem2⟩ => .done ?_
    obtain ⟨b2, push⟩ := b1.write (x := ⟨0, 0, []⟩) stack1 few
      ⟨⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩ rfl (by decide)
    have done := b2.pushed (j := j.under 104) (Nat.zero_le _) eq push
    exact .stack (back := 232) (by decide +kernel) pc2 (sp2.trans sp) (g2.trans g) mem2 b2 rfl given
      (data_rule _ small) nil (by rw [given.plain (.inl none)]; exact done)
  · rw [ite_eq_right zero]
    refine .block (pushBytes (code.now b1.stage.frame) code.1 self spot)
      fun t ⟨pc2, sp2, g2, nil, mem2⟩ => .done ?_
    have seen : v.data.At j.p v.I m1 :=
      item_kept given.data fun x own => ⟨own, b1.stage.frame.same x own⟩
    obtain ⟨b2, push⟩ := b1.write (x := v.data) stack1 few seen rfl (by decide)
    rw [ptr, len, cap] at mem2
    have done := b2.pushed (j := j.under 104) (Nat.zero_le _) eq push
    exact .stack (back := 392) (by decide +kernel) pc2 (sp2.trans sp) (g2.trans g) mem2 b2 rfl given
      (data_rule _ small) nil done

end BtcLean.Impl.ISA.RV64.Loop
