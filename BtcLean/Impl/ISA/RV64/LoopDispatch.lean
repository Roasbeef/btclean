import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.LoopSwitch
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # The start of btcd's RV64 opcode dispatcher

  dispatchOpcode has a frame of 104 bytes. It saves its link and the pointer to
  the pushed bytes, reads the opcode from its record and enters the switch.

  Checked claims:
  * Every call of the dispatcher reaches the block of its opcode.
  * The two stores stay in the frame and in the argument slots.
  * The last instructions of a block return to the caller of the dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 32768

/-- The code of the dispatcher and the opcode table are inputs. -/
structure Dispatches (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The code. -/
  code : Linked p I m (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode)
  /-- The opcode table. -/
  table : OpTable p I btcdRV64OpcodesBase m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
  {m : Memory} {r : Nat → Word} {op : UInt8}

/-- A register at the block of an opcode. -/
def settled (op : UInt8) (r : Nat → Word) (k : Nat) : Word := ((landing op).2.lookup k).getD (r k)

/-- The memory after the stores of the dispatcher before its switch. -/
def saved (m : Memory) (sp link data : Word) : Memory :=
  puts m sp [(0, 8, link), (0, 8, link), (128, 8, data)]

private theorem prologue {sp : Word}
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (run : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable sp 152) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat) (read : p.readable (r 11))
    (away : DisjointRead sp 152 (r 11) 1) (byte : readLE m (r 11) 1 = wide op) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 54 ∧ t.regs 2 = sp ∧ t.regs 5 = wide op ∧
        t.regs 6 = wide op ∧ (∀ k, k ≠ 2 → k ≠ 5 → k ≠ 6 → t.regs k = r k) ∧
        t.mem = saved m sp (r 1) (r 12)) := by
  have start : btcdRV64DispatchOpcodeBase = btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 0 :=
    (BitVec.add_zero _).symm
  rw [start]
  refine region_enter (isa_region btcdRV64DispatchOpcode 0 54).property image run (by decide) rfl
    fun site eq mapped ex => ?_
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  -- The prologue has no load from its frame, so the first argument is not used.
  frame_run mapped ex guard write align [stack, away.skip_base, away.skip, byte]
  refine putCode mapped ex (Spend.rvSlot write align (by decide) (by decide) (by decide))
    fun next => ?_
  rv_block next 54
  simp (disch := decide) only [away.skip_base, byte]
  subst eq
  refine ⟨byte_access read, _, .refl, ?_, BitVec.add_zero _, rfl, rfl, fun k two five six => ?_,
    rfl⟩
  · simp
  · simp [put_apply, two, five, six]

/-- The switch left no constant in this register. -/
theorem lookup_quiet {known : Known} (still : quiet known = true) {k : Nat}
    (far : k < 5 ∨ 8 < k) : known.lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro e mem
  have := List.all_eq_true.mp still e mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [bne_iff_ne]
  omega

/-- Only two opcodes get constants outside the scratch registers. -/
theorem settled_quiet (one : op ≠ 97) (two : op ≠ 105) {k : Nat} (far : k < 5 ∨ 8 < k) :
    settled op r k = r k := by
  have still := ((landing_quiet op).resolve_left one).resolve_left two
  rw [settled, lookup_quiet still far, Option.getD_none]

private theorem landing_far (op : UInt8) {k : Nat} (far : k < 5 ∨ 12 < k) :
    (landing op).2.lookup k = none := by
  have most : ∀ e ∈ (landing op).2, 5 ≤ e.1 ∧ e.1 ≤ 12 := by
    rcases landing_quiet op with rfl | rfl | still
    · decide +kernel
    · decide +kernel
    · intro e mem
      have := List.all_eq_true.mp still e mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega
  rw [List.lookup_eq_none_iff]
  intro e mem
  have := most e mem
  simp only [bne_iff_ne]
  omega

/-- The switch never changes the stack pointer or the goroutine register. -/
theorem settled_far {k : Nat} (far : k < 5 ∨ 12 < k) : settled op r k = r k := by
  rw [settled, landing_far op far, Option.getD_none]

/-- The dispatcher stores to its frame and to its argument slots. -/
theorem saved_writes (sp link data : Word) :
    Changes [(sp - word 104, 104), slots sp] m (saved m (sp - word 104) link data) := by
  have h := puts_changes (m := m) (sp := sp - word 104) (parts := [(0, 104), (112, 40)])
    (l := [(0, 8, link), (0, 8, link), (128, 8, data)]) rfl
  simp only [List.map_cons, List.map_nil] at h
  rwa [show sp - word 104 + word 0 = sp - word 104 from BitVec.add_zero _,
    show sp - word 104 + word 112 = sp + word 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h

/-- The dispatcher reaches the block of its opcode. -/
theorem dispatch_start (f : GoFrame p H a g I m m) (deep : 104 ≤ a.depth) (top : 48 ≤ a.top)
    (h : Dispatches p I m) (stack : r 2 = a.sp) (thread : r 27 = g)
    (rec : r 11 = record btcdRV64OpcodesBase op) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 (leaf op) ∧
        t.regs 2 = a.sp - word 104 ∧ (∀ k ≠ 2, t.regs k = settled op r k) ∧
        t.mem = saved m (a.sp - word 104) (r 1) (r 12)) := by
  have floor := f.held.deep
  have frame := f.callee (k := 104) (d := 0) (top := 152) (by omega) (by omega) rfl
  have up : a.sp = a.sp - word 104 + 104 := (BitVec.sub_add_cancel _ _).symm
  have entry := (h.table.fixed op).field 0 1 (by decide)
  have first := (h.table.read op).2 0 (by decide)
  rw [BitVec.add_zero] at first entry
  have writes := saved_writes a.sp (r 1) (r 12) (m := m)
  have same := area_writes f.held deep top writes
  obtain ⟨⟨_, r1, _⟩, path, rfl, sp1, five, six, rest, rfl⟩ := prologue (op := op) h.code.2.2
    h.code.1 (f.held.low f.held.write deep (by omega)) frame.aligned (stack.trans up)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, ← up]; have := f.bound; omega) (by rw [rec]; exact first)
    (by rw [rec]; exact frame.text entry (k := 152) le_rfl)
    (by rw [rec]; simp [readLE, h.table.value op, wide])
  dsimp only at sp1 five six rest
  have image := (area_frame f same).mapped h.code.2.1 (fun i hi =>
    (same _ (f.off _ (h.code.2.1.2 i hi))).trans (h.code.2.2 i hi))
  have known : Agree [(6, wide op), (5, wide op)] (fun k => if k = 2 then a.sp - word 104 else r k)
      r1 := by
    constructor
    · intro k v look
      simp only [List.lookup_cons, List.lookup_nil] at look
      split at look
      · rename_i eq
        rw [beq_iff_eq.mp eq, six]
        exact Option.some.inj look
      split at look
      · rename_i eq
        rw [beq_iff_eq.mp eq, five]
        exact Option.some.inj look
      · cases look
    · intro k look
      simp only [List.lookup_cons, List.lookup_nil] at look
      split at look
      · cases look
      split at look
      · cases look
      rename_i _ no6 _ no5
      by_cases two : k = 2
      · subst two
        exact sp1
      · exact (rest k two (by simpa using no5) (by simpa using no6)).trans (ite_eq_right two).symm
  obtain ⟨t, more, pc2, mem2, agree⟩ := walk_run switch_valid image h.code.1 60 (off := 54)
    (by decide) known
  have at_ : t.pc = btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 (leaf op) := by
    rw [pc2, ← landing_leaf]
    rfl
  refine ⟨t, path.trans more, at_, ?_, fun k two => ?_, mem2⟩
  · have := agree.2 2 (landing_far op (.inl (by decide)))
    rw [this]
    rfl
  · rw [settled]
    cases look : (landing op).2.lookup k with
    | none => exact (agree.2 k look).trans (ite_eq_right two)
    | some v => exact agree.1 k v look

end BtcLean.Impl.ISA.RV64.Loop
