import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The pops of btcd's RV64 opcodeCheckSigAdd as blocks of code

  The opcode removes the public key, a number and the signature. Between two
  calls it tests for an error and saves the result of the last call.

  Checked claims:
  * With a record of the script path the opcode saves the engine and calls the
    first removal.
  * Without an error each block saves the result and makes the next call.
  * An error of any call goes to the caller of the opcode.
  * After the push of the count the opcode returns the nil error.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra vm at_ : Word}

set_option hygiene false in
/-- Start a block at the given offset of opcodeCheckSigAdd. The numbers are the
start and the length of the region that the block decodes. -/
macro (name := addPiece) "sig_add_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64OpcodeCheckSigAdd $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- The opcode opens its frame and finds the record of the script path. -/
private theorem opens (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp + 1016) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (self : r 14 = vm) (slot : DataAccess p.readable (vm + 424) 8)
    (some : readLE (puts m sp [(0, 8, r 1), (0, 8, r 1)]) (vm + 424) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigAddBase + 58 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 14 = vm ∧ t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1)]) := by
  rw [show btcdRV64OpcodeCheckSigAddBase = btcdRV64OpcodeCheckSigAddBase + BitVec.ofNat 64 0
    from rfl]
  sig_add_piece 0 58
  refine ⟨guard, ?_⟩
  rw [stack, show sp + 1016 + -888 = sp + 128 by rw [BitVec.add_assoc]; rfl,
    ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  change readLE (storeLE 8 (storeLE 8 m (sp + 0#64) (r 1)) (sp + 0#64) (r 1)) (vm + 424) 8 ≠ 0
    at some
  rw [self]
  refine ⟨slot, ?_⟩
  rw [ite_eq_right (by simpa using some)]
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, self, rfl⟩

/-- The opcode saves the engine and calls the removal of the key. -/
private theorem askKey (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp) (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (self : r 14 = vm) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 58, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 76 ∧ t.regs 2 = sp ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(1056, 8, vm), (696, 8, vm + 288)]) := by
  sig_add_piece 58 18
  frame_run mapped ex run write align [stack, self]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, by simp [puts]⟩

/-- The opcode opens its frame, finds the record of the script path and calls
the removal of the key. -/
theorem openAdd (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp + 1016) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (self : r 14 = vm) (slot : DataAccess p.readable (vm + 424) 8)
    (some : readLE (puts m sp [(0, 8, r 1), (0, 8, r 1)]) (vm + 424) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 76 ∧ t.regs 2 = sp ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (1056, 8, vm), (696, 8, vm + 288)]) := by
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, self1, mem1⟩ :=
    opens image run stack guard room write align self slot some
  dsimp only at pc1 sp1 g1 self1 mem1
  subst pc1
  obtain ⟨t, more, pc2, link2, sp2, g2, ten2, zero2, mem2⟩ :=
    askKey (path.mapped image run.2) run sp1 write align self1
  exact ⟨t, path.trans more, pc2, link2, sp2, g2.trans g1, ten2, zero2, by rw [mem2, mem1]; rfl⟩

/-- The opcode saves the key and calls the removal of the number. -/
theorem askCount (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp) (fine : r 13 = 0) (read : Span p.readable sp 1064)
    (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (saved : readLE m (sp + 696) 8 = at_) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 76, r, m⟩ (fun t =>
      t.pc = btcdRV64StackPopIntBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 94 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = at_ ∧
        t.mem = puts m sp [(376, 8, r 12), (360, 8, r 11), (400, 8, r 10)]) := by
  sig_add_piece 76 18
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  frame_run mapped ex read write align [stack, saved]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, by simp [puts]⟩

/-- The opcode saves the number and calls the removal of the signature. -/
theorem askSignature (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (stack : r 2 = sp) (fine : r 11 = 0) (read : Span p.readable sp 1064)
    (write : Span p.writable sp 1064) (align : sp.toNat % 8 = 0)
    (saved : readLE m (sp + 696) 8 = at_) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigAddBase + 94, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigAddBase + 112 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = at_ ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(384, 8, r 10)]) := by
  sig_add_piece 94 18
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  frame_run mapped ex read write align [stack, saved]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, by simp [puts]⟩

/-- An error of a removal goes to the caller. PopInt returns the type word of its
error in another register than nipN. -/
theorem popFailed {k : Word} {err : Nat}
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (place : (k = 76 ∧ err = 13) ∨ (k = 94 ∧ err = 11) ∨ (k = 112 ∧ err = 13)) (bad : r err ≠ 0)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigAddBase + k, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 1016 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r err ∧ t.mem = m) := by
  have ex : Need (some p) (fun p =>
      TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size) :=
    Need.some.mpr run
  rcases place with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rv_block image
    rw [ite_eq_left (by simpa using bad)]
    rv_block image
    rw [stack, link]
    exact ⟨read, even, rfl, trivial⟩

/-- After the push of the count the opcode returns the nil error. -/
theorem leaveAdd {k : Word}
    (image : Mapped btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd m)
    (run : TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size)
    (place : k = 750 ∨ k = 846) (stack : r 2 = sp) (link : readLE m sp 8 = ra)
    (even : ra &&& ~~~1 = ra) (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigAddBase + k, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 1016 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p =>
      TextAccess p btcdRV64OpcodeCheckSigAddBase btcdRV64OpcodeCheckSigAdd.size) :=
    Need.some.mpr run
  rcases place with rfl | rfl
  all_goals
    rv_block image
    rw [stack, link]
    exact ⟨read, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.SigAdd
