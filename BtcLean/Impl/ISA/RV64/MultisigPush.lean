import BtcLean.Impl.ISA.RV64.ExecutePushStore
import BtcLean.Impl.ISA.RV64.MultisigSeat
import BtcLean.Impl.ISA.StackPush

/-!
  # The RV64 OP_CHECKMULTISIG opcode pushes its answer

  Checked claims:
  * The false item is empty. The true item is a new byte that holds one.
  * The opcode stores the item in the first free row of the main stack and
    returns without an error.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The answer is false. NULLFAIL is off, so the opcode takes an empty item. -/
theorem falseItem {left word0 : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : r 10 = vm) (wide : r 7 = 24) (rest : r 18 = left) (some : 0 < left.toInt)
    (flags : readLE m vm 4 = word0) (off : word0 &&& 512 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2438, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2502 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = vm ∧
        t.regs 7 = 24 ∧ t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.mem = m) := by
  have word := slot_first 4 seat.engine seat.lined (by decide) (by decide)
  enter_piece 2438 36
  rw [rest, ite_eq_right (by simpa using some)]
  rv_block mapped
  piece_run [self, word, flags]
  rw [off, ite_eq_left (by decide)]
  rv_block mapped
  rw [rest, ite_eq_right (by simpa using some)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, self, wide, rfl, rfl, rfl⟩

/-- The answer is true, so the opcode asks for a new byte. -/
theorem askTrue {left : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (rest : r 18 = left) (none : left.toInt ≤ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2438, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 2486 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64TrueTypeBase ∧ t.mem = m) := by
  enter_piece 2438 48
  rw [rest, ite_eq_left (by simpa using none)]
  rv_block mapped
  rw [rest, ite_eq_left (by simpa using none)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

/-- The opcode writes the byte 1 for true. -/
theorem trueItem {cell : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (at_ : r 10 = cell)
    (self : readLE (storeLE 1 m cell 1) (sp + 640) 8 = vm) (access : p.writable cell) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2486, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2502 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = vm ∧
        t.regs 7 = 24 ∧ t.regs 5 = 1 ∧ t.regs 6 = cell ∧ t.mem = storeLE 1 m cell 1) := by
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 2486 16).property seat.image
    seat.run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 16
  rw [at_]
  refine putCode mapped ex (byte_access access) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped 16
  piece_run [at_, self]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
-- One block holds the test of the slice and the four stores.
/-- The opcode pushes the item on the main stack. -/
theorem pushItem {main : Word} {d slots : Nat} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : r 10 = vm) (wide : r 7 = 24)
    (header : NewEngine.SliceAt m (vm + 288) main (word d) (word slots))
    (space : d + 1 ≤ slots) (small : slots < 2 ^ 32)
    (engine : Span p.writable vm 440)
    (write : Span p.writable (StackPush.slot main d) 24)
    (align : (StackPush.slot main d).toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2502, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2644 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = StackPush.write m vm main d (r 6) (r 5) (r 5)) := by
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a288 : DataAccess p.readable (vm + 288) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a304 : DataAccess p.readable (vm + 304) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have first : readLE m (vm + 288) 8 = main := by
    simpa using header.1
  have long : readLE m (vm + 296) 8 = word d := by
    rw [show vm + 296 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]; exact header.2.1
  have room : readLE m (vm + 304) 8 = word slots := by
    rw [show vm + 304 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]; exact header.2.2
  have succ : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  have place : word (d + 1) * 24 + (-24 + main) = StackPush.slot main d := by
    rw [← Execute.slotAddress main d, BitVec.mul_comm, BitVec.add_assoc]
    rfl
  have shift (c : Word) : word (d + 1) * 24 + (-24 + (main + c)) = StackPush.slot main d + c := by
    rw [← place]
    simp only [BitVec.add_assoc]
  enter_piece 2502 142
  piece_run [self, a296, a288, a304, first, long, room, succ]
  have count (n : Nat) (h : n ≤ slots) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by rw [count _ space, count _ le_rfl]; simpa using space)]
  rv_block mapped
  simp only [self]
  row_store engine seat.lined
  simp only [wide, place, shift, store64]
  row_store write align
  row_store write align
  have addr : site + (110#64 + (8237056 + -1532)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
      (StackPush.slot main d + 8) (r 5)) (StackPush.slot main d + 16) (r 5))
      btcdRV64Barrier 4 = 0 :=
    ((slotFlag.storeField 16 8 (by decide)).read_store _ _).trans
      (((slotFlag.storeField 8 8 (by decide)).read_store _ _).trans
        (((engineFlag.storeField 296 8 (by decide)).read_store _ _).trans off))
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped 142
  subst eq
  exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, stack, rfl,
    by simp [StackPush.write, store64]⟩

/-- The opcode returns without an error. -/
theorem leavePush {back : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64OpCheckMultiSigBase + 2644, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 600 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
        t.mem = m) := by
  have mapped := seat.image
  have ex : Need (some p) (fun p => TextAccess p btcdRV64OpCheckMultiSigBase
      btcdRV64OpCheckMultiSig.size) := Need.some.mpr seat.run
  rv_block mapped
  rw [stack, link]
  exact ⟨slot_first 8 seat.read seat.align (by decide) (by decide), even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Multisig
