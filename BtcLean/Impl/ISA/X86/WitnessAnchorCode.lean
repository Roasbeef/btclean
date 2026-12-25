import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # The test for the pay-to-anchor program on x86-64

  IsPayToAnchor looks at the version, the size and two bytes of a witness
  program. The result of a spend does not depend on its answer.

  Checked claims:
  * The low byte of the result is zero or one.
  * The function writes only its own frame and restores the stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard back obj ptr : Word} {r : Nat → Word}
  {f : Flags} {v n : Nat}

/-- The entry of IsPayToAnchor. -/
abbrev anchorEntry : Word := coreAMD64IsPayToAnchorBase

/-- The function returns to its caller with a truth value. -/
structure AnchorDone (r : Nat → Word) (m : Memory) (fs sp back : Word) (t : State) : Prop where
  /-- The return. -/
  pc : t.pc = back
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The other registers. -/
  regs : ∀ j ∈ calleeSaved, t.regs j = r j
  /-- The answer. -/
  value : (t.regs 0).truncate 8 = 0#8 ∨ (t.regs 0).truncate 8 = 1#8
  /-- The frame. -/
  mem : Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem

/-- The epilogue. -/
private theorem anchorLeave (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551584#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨anchorEntry + 29, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ (∀ j, j ≠ 2 → j ≠ 4 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked .anchor).2
  replace linked := (linked .anchor).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 2 linked ex room [top, saved, canary, link, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, fun j two four => by simp [two, four]⟩

/-- The function answers with zero or one. -/
theorem anchorTest (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard)
    (away : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (fs + 40#64) 8)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (object : r 6 = obj) (read : UserSpan p.readable obj 16)
    (objAway : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word n)
    (small : n < 2 ^ 32) (bytes : UserSpan p.readable ptr n) :
    CheckedArrives p ⟨anchorEntry, r, f, m, fs⟩ (AnchorDone r m fs sp back) := by
  have keep : Changes (spots sp [(18446744073709551592#64, 8)]) m
      (storeLE 8 m (sp + 18446744073709551592#64) guard) := by spot_changes
  have write := room.spots (os := [(18446744073709551592#64, 8)]) (by decide)
  have leave {g : Nat → Word} {f' : Flags} (g4 : g 4 = sp + 18446744073709551584#64)
      (kept : ∀ j ∈ calleeSaved, g j = r j)
      (value : (g 0).truncate 8 = 0#8 ∨ (g 0).truncate 8 = 1#8) :
      CheckedArrives p ⟨anchorEntry + 29, g, f',
        storeLE 8 m (sp + 18446744073709551592#64) guard, fs⟩ (AnchorDone r m fs sp back) := by
    have guarded : readLE (storeLE 8 m (sp + 18446744073709551592#64) guard) (fs + 40#64) 8 =
        guard := (StackReads.foreign away _ (by decide)).trans canary
    have linkAt : readLE (storeLE 8 m (sp + 18446744073709551592#64) guard)
        (sp + 18446744073709551608#64) 8 = back := (keep.read (.single (show
      SlotsApart (18446744073709551592#64, 8) (18446744073709551608#64, 8) by
        decide).spots.reads)).trans link
    obtain ⟨user, t, path, pc, tls, top, regs, mem⟩ := anchorLeave (r := g) (f := f') (fs := fs)
      (linked.changes keep write) room g4 tls guarded (Scan.read_eight ..) linkAt user
    refine ⟨user, t, path, pc, tls, top, fun j mem => ?_, ?_, ?_⟩
    · refine (regs j ?_ ?_).trans (kept j mem) <;> rintro rfl <;> simp [calleeSaved] at mem
    · rwa [regs 0 (by decide) (by decide)]
    · rw [mem]
      spot_changes
  have ex := (linked .anchor).2
  replace linked := (linked .anchor).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top, canary]
  have o0 : UserSpan p.readable obj 8 := read.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := read.at_ 8 8 (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) obj 8 := fun i lt =>
    objAway i (by omega)
  have a8 := objAway.field 8 8 (by decide)
  have unit : ((1#64).truncate 32).zeroExtend 64 = 1#64 := by decide
  cases one : ((r 7).truncate 32).zeroExtend 64 == 1#64
  · x86_steps 1 linked ex room [unit, one, Bool.false_eq_true, ↓reduceIte] 29
    refine leave ?_ ?_ ?_
    · simp [put_apply]
    · simp [calleeSaved, put_apply]
    · simp [put_apply]
  · have two : (word n == 2#64) = decide (n = 2) := Counts.same (by omega) (by decide)
    x86_steps 1 linked ex room [unit, one, ↓reduceIte]
    x86_steps 1 linked ex room [object, StackReads.foreign a0, StackReads.foreign a8, first, last,
      Counts.distance, two]
    by_cases size : n = 2
    · subst size
      have b0 : UserSpan p.readable ptr 1 := bytes.head 1 (by decide)
      have b1 : UserSpan p.readable (ptr + 1#64) 1 := bytes.at_ 1 1 (by decide)
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex room [BitVec.zero_add, BitVec.add_zero]
      split
      · refine leave ?_ ?_ ?_
        · simp [put_apply]
        · simp [calleeSaved, put_apply]
        · simp [put_apply]
      · x86_steps 1 linked ex room [BitVec.zero_add, BitVec.add_zero] 29
        refine leave ?_ ?_ ?_
        · simp [put_apply]
        · simp [calleeSaved, put_apply]
        · simp only [put_apply, ↓reduceIte]
          split
          · exact .inr (by decide)
          · exact .inl (by decide)
    · simp only [size, decide_false, Bool.not_false, ↓reduceIte]
      refine leave ?_ ?_ ?_
      · simp [put_apply]
      · simp [calleeSaved, put_apply]
      · simp [put_apply]

end BtcLean.Impl.ISA.X86.Witness
