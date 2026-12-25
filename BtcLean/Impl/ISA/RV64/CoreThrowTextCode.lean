import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreHeapService
import BtcLean.Impl.ISA.RV64.CoreThrowCode
import BtcLean.Impl.ISA.RV64.CoreThrowService
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # A std::string from a C string on RV64

  The constructor of `CScriptNum` keeps the text of its error in a
  `std::string` in its frame. A string has a pointer, a length and 16 bytes
  that hold either a short text or the capacity.

  Checked claims:
  * The constructor of the string calls strlen, operator new and memcpy with
    the right arguments. It writes only the string, the last byte of the new
    block and its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.beyond Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {cell q src back guard buf : Word} {r g : Nat → Word}
  {n : Nat}

/-- The stack that the constructor of `CScriptNum` may use for its calls. -/
abbrev ThrowRoom (p : Permissions) (q : Word) : Prop := Room p 16384 80 0 q

/-- Both functions see the stack guard. -/
abbrev ThrowGuard (p : Permissions) (m : Memory) (q cell guard : Word) : Prop :=
  GuardSeen p m (q - BitVec.ofNat 64 16384) 16464 cell guard

/-- The saved words of the caller. -/
def textSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551560#64, guard), (18446744073709551568#64, g 20),
    (18446744073709551576#64, g 19), (18446744073709551584#64, g 18),
    (18446744073709551592#64, g 9), (18446744073709551600#64, g 8),
    (18446744073709551608#64, back)]

/-- The registers that the function does not use. -/
def textHeld : List Nat := [3, 4, 21, 22, 23, 24, 25, 26, 27]

/-- The table entry of the stack guard, relative to the function. -/
private theorem textGuard : coreRV64StringNewBase + 12880212#64 = guardSlot := by decide

/-- The prologue calls strlen. -/
theorem textEnter (code : ThrowLinked p m) (room : ThrowRoom p q)
    (seen : ThrowGuard p m q cell guard) (top : r 2 = q) (link : r 1 = back)
    (at_ : r 10 = q + 8#64) (from_ : r 11 = src) (some : src ≠ 0) :
    CheckedArrives p ⟨coreRV64StringNewBase, r, m⟩ (fun t =>
      t.pc = ThrowService.length.base ∧ t.regs 1 = coreRV64StringNewBase + 50 ∧
      t.regs 2 = q + 18446744073709551552#64 ∧ t.regs 10 = src ∧
      Changes (spots q [(18446744073709551552#64, 64), (8#64, 8)]) m t.mem ∧
      Slots t.mem q (textSaved r guard back) ∧ t.regs 9 = q + 8#64 ∧ t.regs 19 = src ∧
      t.regs 18 = q + 24#64 ∧ t.regs 20 = cell ∧ ∀ j ∈ textHeld, t.regs j = r j) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rw [show coreRV64StringNewBase = coreRV64StringNewBase + 0 by decide]
  have none : (src == 0#64) = false := beq_eq_false_iff_ne.mpr some
  have g1 := seen.slotRead
  have g2 := seen.read
  rv_steps 10 linked ex room [top, link, at_, from_, textGuard, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, none]
  refine ⟨_, .refl, by dsimp only [ThrowService.base]; decide, rfl, rfl, rfl, by rv_spots, ?_,
    rfl, rfl, rfl, rfl, by simp [textHeld, put_apply]⟩
  simp only [Slots, textSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]

/-- A text of at least 16 bytes needs a block. -/
theorem textRequest (code : ThrowLinked p m) (length : r 10 = 22) :
    CheckedArrives p ⟨coreRV64StringNewBase + 50, r, m⟩ (fun t =>
      t.pc = HeapService.new.base ∧ t.regs 1 = coreRV64StringNewBase + 122 ∧ t.mem = m ∧
      t.regs 10 = word 23 ∧ t.regs 8 = 22 ∧
      ∀ j ∈ 2 :: 9 :: 18 :: 19 :: 20 :: textHeld, t.regs j = r j) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rv_steps 2 linked ex linked [length, Nat.reduceLT]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl,
    by simp [textHeld, put_apply]⟩

/-- The string gets the block and its capacity. The text is copied. -/
theorem textCopy (code : ThrowLinked p m) (_room : ThrowRoom p q) (block : r 10 = buf)
    (length : r 8 = 22) (at_ : r 9 = q + 8#64) (from_ : r 19 = src) :
    CheckedArrives p ⟨coreRV64StringNewBase + 122, r, m⟩ (fun t =>
      t.pc = HeapService.copy.base ∧ t.regs 1 = coreRV64StringNewBase + 138 ∧
      t.regs 10 = buf ∧ t.regs 11 = src ∧ t.regs 12 = word 22 ∧
      Changes (spots q [(8#64, 24)]) m t.mem ∧ readLE t.mem (q + 8#64) 8 = buf ∧
      readLE t.mem (q + 24#64) 8 = 22 ∧
      ∀ j ∈ 2 :: 8 :: 9 :: 19 :: 20 :: textHeld, t.regs j = r j) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rv_steps 3 linked ex _room [length, block, at_, from_]
  refine ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl, by rv_spots,
    ?_, ?_, by simp [textHeld, put_apply]⟩ <;> rv_norm [block]

/-- The length and the zero byte are stored, and the epilogue restores the
registers. -/
theorem textLeave (code : ThrowLinked p m) (room : ThrowRoom p q)
    (seen : ThrowGuard p m q cell guard) (top : r 2 = q + 18446744073709551552#64)
    (length : r 8 = 22) (at_ : r 9 = q + 8#64) (cell_ : r 20 = cell) (even : back.toNat % 2 = 0)
    (block : readLE m (q + 8#64) 8 = buf) (into : Span p.writable (buf + 22#64) 1)
    (gap : DisjointRead (buf + 22#64) 1 (q - BitVec.ofNat 64 16384) 16464)
    (far : DisjointRead (buf + 22#64) 1 cell 8)
    (saves : Slots m q (textSaved g guard back)) (kept : ∀ j ∈ textHeld, r j = g j) :
    CheckedArrives p ⟨coreRV64StringNewBase + 138, r, m⟩ (fun t => t.pc = back ∧
      t.regs 2 = q ∧ (∀ j ∈ saved, t.regs j = g j) ∧
      t.mem = storeLE 1 (storeLE 8 m (q + 16#64) 22) (buf + 22#64) 0) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  simp only [Slots, textSaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := saves
  have g2 := seen.read
  have write : DataAccess p.writable (buf + 22#64) 1 := ⟨Nat.mod_one _, into⟩
  have own (o : Word) (skip : ∀ i : Fin 8, 8 ≤ (o + BitVec.ofNat 64 i.val - 16#64).toNat)
      (fit : (o + BitVec.ofNat 64 16384).toNat + 8 ≤ 16464) :
      readLE (storeLE 1 (storeLE 8 m (q + 16#64) 22) (buf + 22#64) 0) (q + o) 8 =
        readLE m (q + o) 8 :=
    (X86.StackReads.beyondTop gap o le_rfl fit).trans (X86.StackReads.skip 16#64 o skip)
  replace s0 := (own _ (by decide) (by decide)).trans s0
  replace s1 := (own _ (by decide) (by decide)).trans s1
  replace s2 := (own _ (by decide) (by decide)).trans s2
  replace s3 := (own _ (by decide) (by decide)).trans s3
  replace s4 := (own _ (by decide) (by decide)).trans s4
  replace s5 := (own _ (by decide) (by decide)).trans s5
  replace s6 := (own _ (by decide) (by decide)).trans s6
  have guardAt : readLE (storeLE 1 (storeLE 8 m (q + 16#64) 22) (buf + 22#64) 0) cell 8 = guard :=
    (far.read_store (storeLE 8 m (q + 16#64) 22) 0).trans
      ((StackReads.foreign seen.gap 16#64 (by decide)).trans seen.value)
  rv_steps 3 linked ex room [top, length, at_, block]
  generalize storeLE 1 (storeLE 8 m (q + 16#64) 22) (buf + 22#64) 0 = heap at *
  rv_steps 2 linked ex room [top, cell_, s0, s1, s2, s3, s4, s5, s6, guardAt, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, rfl, ?_, rfl⟩
  simp only [textHeld, List.forall_mem_cons] at kept
  simp [saved, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreSpend
