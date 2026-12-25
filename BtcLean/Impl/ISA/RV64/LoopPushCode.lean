import BtcLean.Impl.ISA.RV64.LoopBlock
import BtcLean.Impl.ISA.RV64.PushNumberCode

/-!
  # The data pushes in btcd's RV64 dispatcher

  The dispatcher pushes the bytes of a data push itself. The empty push of OP_0
  has its own copy of the code. This module runs both copies.

  Checked claims:
  * Each copy keeps the address of the engine in an argument slot and makes the
    four stores of a push.
  * The code never calls runtime.growslice if there is room.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {vm main : Word} {d slots : Nat}

/-- What the code of a push needs from the main stack. -/
structure PushSpot (p : Permissions) (m : Memory) (vm main : Word) (d slots : Nat) : Prop where
  /-- The engine can be read. -/
  engine : Span p.readable vm 440
  /-- It is aligned. -/
  lined : vm.toNat % 8 = 0
  /-- The slice of the stack. -/
  header : NewEngine.SliceAt m (vm + 288) main (word d) (word slots)
  /-- There is room for one more item. -/
  space : d + 1 ≤ slots
  /-- The array is not too large. -/
  small : slots < 2 ^ 32
  /-- The depth can be written. -/
  update : DataAccess p.writable (vm + 296) 8
  /-- The next row can be written. -/
  write : Span p.writable (StackPush.slot main d) 24
  /-- The row is aligned. -/
  align : (StackPush.slot main d).toNat % 8 = 0
  /-- The flag of the write barrier can be read. -/
  flag : DataAccess p.readable btcdRV64Barrier 4
  /-- The write barrier is off. -/
  off : readLE m btcdRV64Barrier 4 = 0
  /-- The flag is not the depth. -/
  depthFlag : DisjointRead (vm + 296) 8 btcdRV64Barrier 4
  /-- The flag is not in the row. -/
  rowFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4

/-- The words of the slice, and the addresses that the code computes. -/
private theorem PushSpot.facts (s : PushSpot p m vm main d slots) :
    (DataAccess p.readable (vm + 296) 8 ∧ DataAccess p.readable (vm + 288) 8 ∧
      DataAccess p.readable (vm + 304) 8) ∧
    (readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = word d ∧
      readLE m (vm + 304) 8 = word slots) ∧ word d + 1 = word (d + 1) ∧
    (24 * word (d + 1) + (-24 + main) = StackPush.slot main d ∧
      ∀ c : Word, 24 * word (d + 1) + (-24 + (main + c)) = StackPush.slot main d + c) ∧
    (word (d + 1)).toNat ≤ (word slots).toNat := by
  have place : 24 * word (d + 1) + (-24 + main) = StackPush.slot main d := by
    rw [← Execute.slotAddress main d, BitVec.add_assoc]
    rfl
  have room := s.space
  have small := s.small
  refine ⟨⟨Spend.rvSlot s.engine s.lined (by decide) (by decide) (by decide),
    Spend.rvSlot s.engine s.lined (by decide) (by decide) (by decide),
    Spend.rvSlot s.engine s.lined (by decide) (by decide) (by decide)⟩,
    ⟨by simpa using s.header.1, ?_, ?_⟩, by simp [word, BitVec.ofNat_add], ⟨place, fun c => ?_⟩, ?_⟩
  · rw [show vm + 296 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]
    exact s.header.2.1
  · rw [show vm + 304 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]
    exact s.header.2.2
  · rw [← place]
    simp only [BitVec.add_assoc]
  · rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The stores of a push miss the flag of the write barrier. -/
private theorem PushSpot.quiet (s : PushSpot p m vm main d slots) (len cap : Word) :
    readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
      (StackPush.slot main d + 8) len) (StackPush.slot main d + 16) cap) btcdRV64Barrier 4 = 0 :=
  ((s.rowFlag.storeField 16 8 (by decide)).read_store _ _).trans
    (((s.rowFlag.storeField 8 8 (by decide)).read_store _ _).trans
      ((s.depthFlag.read_store _ _).trans s.off))

/-- OP_0 pushes the empty slice. -/
theorem pushEmpty
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (run : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (self : r 10 = vm) (s : PushSpot p m vm main d slots) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 100, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word 232 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.mem = StackPush.write m vm main d 0 0 0) := by
  obtain ⟨⟨a296, a288, a304⟩, ⟨first, long, room⟩, succ, ⟨place, shift⟩, fits⟩ := s.facts
  have zero := s.quiet 0 0
  obtain ⟨engine, lined, _, _, _, update, write, align, flag, _, _, _⟩ := s
  refine region_enter (isa_region btcdRV64DispatchOpcode 100 132).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex engine engine lined [self, a296, a288, a304, first, long, room, succ]
  rw [ite_eq_left (by simpa using fits)]
  rv_block mapped
  simp only [self, BitVec.reduceAdd]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place, shift, store64]
  row_store write align
  row_store write align
  have addr : site + (100#64 + (8179712 + -1736)) = btcdRV64Barrier := by subst eq; rfl
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  refine putCode mapped ex (slot_first 8 write align (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped 132
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [StackPush.write]⟩

/-- A data push pushes the slice of its bytes. -/
theorem pushBytes
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (run : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (self : r 10 = vm) (s : PushSpot p m vm main d slots) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 242, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word 392 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.mem = StackPush.write m vm main d (r 12) (r 13) (r 14)) := by
  obtain ⟨⟨a296, a288, a304⟩, ⟨first, long, room⟩, succ, ⟨place, shift⟩, fits⟩ := s.facts
  have zero := s.quiet (r 13) (r 14)
  obtain ⟨engine, lined, _, _, _, update, write, align, flag, _, _, _⟩ := s
  refine region_enter (isa_region btcdRV64DispatchOpcode 242 150).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex engine engine lined [self, a296, a288, a304, first, long, room, succ]
  rw [ite_eq_left (by simpa using fits)]
  rv_block mapped
  simp only [self, BitVec.reduceAdd]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place, shift, store64]
  row_store write align
  row_store write align
  have addr : site + (114#64 + (8179712 + -1892)) = btcdRV64Barrier := by subst eq; rfl
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  refine putCode mapped ex (slot_first 8 write align (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped 150
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [StackPush.write]⟩

end BtcLean.Impl.ISA.RV64.Loop
