import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopSwitch
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The start of btcd's x86-64 opcode dispatcher

  dispatchOpcode has a frame of 104 bytes with the saved frame pointer. It
  spills the engine and the pushed bytes to its argument slots, reads the
  opcode from its record and jumps through the table.

  Checked claims:
  * Every call of the dispatcher reaches the block of its opcode.
  * The stores stay in the frame and in the argument slots.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (puts puts_changes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 65536

/-- The code of the dispatcher, its jump table and the opcode table are
inputs. -/
structure Dispatches (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The code. -/
  code : Linked p I m (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)
  /-- The jump table can be read. -/
  read : Span p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size
  /-- The jump table is an input. -/
  fixed : Span I btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size
  /-- Its entries. -/
  targets : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets m
  /-- The opcode table. -/
  table : OpTable p I btcdAMD64OpcodesBase m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
  {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word} {op : UInt8}

/-- The memory after the stores of the dispatcher. Its frame starts at `sp`. -/
def saved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  puts m sp [(96, 8, r 5), (112, 8, r 0), (128, 8, r 1), (144, 8, r 6), (136, 8, r 7)]

private theorem prologue {sp : Word}
    (code : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable sp 152) (stack : r 4 = sp + 104)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 104).toNat) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 47 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 96 ∧
        (∀ k, k ≠ 4 → k ≠ 5 → t.regs k = r k) ∧ t.mem = saved m sp r) := by
  x86_block code
  x86_norm [stack]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (Execute.above room)]
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 96 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 112 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 128 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 144 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 136 8 (by decide)) fun code => ?_
  refine ⟨(ex.2 47 (by decide)).1, _, .refl, rfl, ?_, ?_, fun k four five => ?_, rfl⟩
  · simp only [put_apply, ↓reduceIte]
  · simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
  · simp only [put_apply, four, five, ↓reduceIte]

/-- The dispatcher stores to its frame and to its argument slots. -/
theorem saved_writes (sp : Word) :
    Changes [(sp - word 104, 104), slots sp] m (saved m (sp - word 104) r) := by
  have h := puts_changes (m := m) (sp := sp - word 104) (parts := [(0, 104), (112, 40)])
    (l := [(96, 8, r 5), (112, 8, r 0), (128, 8, r 1), (144, 8, r 6), (136, 8, r 7)]) rfl
  simp only [List.map_cons, List.map_nil] at h
  rwa [show sp - word 104 + word 0 = sp - word 104 from BitVec.add_zero _,
    show sp - word 104 + word 112 = sp + word 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h

/-- The dispatcher reaches the block of its opcode. -/
theorem dispatch_start (user : Canonical p) (fr : GoFrame p H a g I m m) (deep : 104 ≤ a.depth)
    (top : 48 ≤ a.top) (h : Dispatches p I m) (stack : r 4 = a.sp) (thread : r 14 = g)
    (rec : r 3 = record btcdAMD64OpcodesBase op) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + word (leaf op) ∧ t.regs 4 = a.sp - word 104 ∧
        t.regs 5 = a.sp - word 8 ∧ t.regs 2 = wide op ∧
        (∀ k, k ≠ 2 → k ≠ 4 → k ≠ 5 → k ≠ 8 → t.regs k = r k) ∧
        t.mem = saved m (a.sp - word 104) r) := by
  have floor := fr.held.deep
  have up : a.sp = a.sp - word 104 + 104 := (BitVec.sub_add_cancel _ _).symm
  have same := area_writes fr.held deep top (saved_writes a.sp (r := r) (m := m))
  have code := h.code
  have entry := (h.table.fixed op).field 0 1 (by decide)
  have first := (h.table.read op).field 0 1 (by decide)
  rw [BitVec.add_zero] at first entry
  have fixed {b : Word} {n : Nat} (span : Span I b n) (i : Nat) (lt : i < n) :
      saved m (a.sp - word 104) r (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) :=
    same _ (fr.off _ (span.2 i lt))
  have byte : saved m (a.sp - word 104) r (r 3) = op.toBitVec := by
    rw [rec, ← h.table.value op]
    simpa using fixed entry 0 (by decide)
  refine arrives_bind (prologue (sp := a.sp - word 104) code.2.2 code.1
    (user.write (fr.held.low fr.held.write deep (by omega))) (stack.trans up)
    (by rw [thread]; exact user.read fr.guard.2.1)
    (by rw [thread, ← up]; have := fr.bound; omega))
    fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, bp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 bp1 regs1 mem1
  subst pc1 mem1
  have rbx := regs1 3 (by decide) (by decide)
  have lt := op.toNat_lt
  refine arrives_mono (Opcode.jump (fun i hi => (fixed code.2.1 i hi).trans (code.2.2 i hi))
    code.1 (fun i hi => (fixed h.fixed i hi).trans (h.targets i hi))
    (by rw [rbx, rec]; exact user.read first)
    (by
      rw [rbx, byte]
      refine user.read (h.read.field (8 * op.toNat) 8 ?_)
      change 8 * op.toNat + 8 ≤ 2048
      omega)) fun t ⟨pc2, mem2, _, _, two, _, regs2⟩ => ?_
  rw [rbx, byte] at pc2 two
  refine ⟨pc2.trans (target_leaf op), (regs2 4 (by decide) (by decide)).trans sp1, ?_, two,
    fun k no2 no4 no5 no8 => (regs2 k no2 no8).trans (regs1 k no4 no5), mem2⟩
  rw [regs2 5 (by decide) (by decide), bp1, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.sub_eq_add_neg]
  rfl

end BtcLean.Impl.ISA.X86.Loop
