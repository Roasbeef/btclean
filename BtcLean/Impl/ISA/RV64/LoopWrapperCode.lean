import BtcLean.Impl.ISA.RV64.LoopRoundsCode

/-!
  # The code of btcd's Execute on RV64

  Execute is a small function around the loop. It returns nil for a script
  version other than zero and calls the debug loop if there is a callback. In
  the normal case it returns the result of the loop.

  Checked claims:
  * With version zero and without a callback Execute calls the loop.
  * It returns the result of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

namespace Wrapper

set_option hygiene false in
/-- Decode a stretch of Execute. The numbers are its start and its length. -/
macro "wrap_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64Execute $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len))

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f vm ra : Word}

/-- Execute opens its frame. -/
theorem opened (image : Mapped btcdRV64ExecuteBase btcdRV64Execute m)
    (run : TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
    (stack : r 2 = f + 16) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + 16).toNat)
    (write : Span p.writable f 16) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteBase, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteBase + word 28 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = puts m f [(0, 8, r 1), (0, 8, r 1)] := by
  rw [show btcdRV64ExecuteBase = btcdRV64ExecuteBase + BitVec.ofNat 64 0 from rfl]
  wrap_piece 0 28
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- It reads the version and the callback, and it calls the loop. -/
theorem calls (image : Mapped btcdRV64ExecuteBase btcdRV64Execute m)
    (run : TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (version : readLE m (vm + 80) 2 = 0) (callback : readLE m (vm + 432) 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteBase + word 28, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteLoopBase ∧ t.regs 1 = btcdRV64ExecuteBase + word 60 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m := by
  have half : DataAccess p.readable (vm + 80) 2 := by
    have a := (Spend.rvSlot (off := 80) (n := 8) read align (by decide)
      (by decide) (by decide)).1
    exact ⟨by omega, read.field 80 2 (by decide)⟩
  wrap_piece 28 32
  rw [self]
  refine ⟨half, ?_⟩
  erw [version]
  rw [ite_eq_right (by decide)]
  rv_block mapped 32
  rw [self]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  erw [callback]
  rw [ite_eq_left (by decide)]
  rv_block mapped 32
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, self, rfl⟩

/-- Execute returns the result of the loop. -/
theorem leaves (image : Mapped btcdRV64ExecuteBase btcdRV64Execute m)
    (run : TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
    (stack : r 2 = f) (area : DataAccess p.readable f 8) (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64ExecuteBase + word 60, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 16 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.mem = m := by
  wrap_piece 60 8
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

end Wrapper

end BtcLean.Impl.ISA.RV64.Loop
