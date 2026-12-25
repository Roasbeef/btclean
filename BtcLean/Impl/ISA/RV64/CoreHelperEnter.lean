import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The entry of Core's EvalChecksig on RV64

  The prologue saves the registers of the caller and clears an empty script
  object. A script code of more than 28 bytes gets a block.

  Checked claims:
  * The machine steps up to the copy of the script code or to malloc.
  * Every argument is in its register, and the caller's registers, its
    return address and the stack guard are saved.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots StackReads.foreign StackReads.foreignTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : HelperCall}
  {guard start : Word} {n : Nat}

/-- The slots that the prologue writes. -/
def helperEntered : List (Word × Nat) := [(8, 8), (20, 4), (56, 32), (120, 120)]

/-- The table entry of the stack guard, relative to the function. -/
private theorem helperGuard : coreRV64EvalCheckSigBase + 7061336#64 = guardSlot := by
  decide

/-- From the entry to the copy or to the request of a block. -/
theorem helperEnter (linked : Linked p m) (room : Room p 65536 240 0 E.sp)
    (top : r 2 = E.sp + 240#64) (kept : ∀ j ∈ saved, r j = E.g j) (link : r 1 = E.back)
    (seen : GuardSeen p m (E.sp - BitVec.ofNat 64 65536) (65536 + 240) E.cell guard)
    (sig : r 10 = E.sig) (key : r 11 = E.key) (first : r 12 = start)
    (last : r 13 = start + word n) (small : n < 2 ^ 30)
    (flags : r 15 = X86.Eval.Consensus.argument E.flags) (checker : r 16 = E.checker)
    (kind : r 17 = versionWord E.version)
    (errArg : readLE m (E.sp + 240#64) 8 = E.err)
    (errRead : DataAccess p.readable (E.sp + 240#64) 8)
    (outArg : readLE m (E.sp + 248#64) 8 = E.out)
    (outRead : DataAccess p.readable (E.sp + 248#64) 8) :
    CheckedArrives p ⟨helperEntry + 0, r, m⟩ (fun t =>
      HelperHold E t.regs ∧ t.regs 24 = word n ∧ t.regs 25 = word n ∧ t.regs 26 = 28#64 ∧
      t.regs 27 = start + word n ∧ Changes (spots E.sp helperEntered) m t.mem ∧
      Slots t.mem E.sp (helperSaved E.g guard E.back) ∧
      if n ≤ 28 then t.pc = helperEntry + 572 ∧ t.regs 12 = start
      else t.pc = HeapService.malloc.base ∧ t.regs 1 = helperEntry + 322 ∧
        t.regs 10 = word n ∧ readLE t.mem (E.sp + 8#64) 8 = start) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  rv_steps 14 linked ex room [top, sig, key, first, last, flags, checker, kind, errArg, outArg,
    helperGuard, seen.slot, seen.value, link, StackReads.foreign seen.slotGap,
      StackReads.foreign seen.gap]
  have k1 : decide ((1#64 : Word).toInt < (versionWord E.version).toInt) = false := by
    unfold versionWord
    split <;> decide
  have k2 : decide ((0#64 : Word).toInt ≤ (versionWord E.version).toInt) = true := by
    unfold versionWord
    split <;> decide
  have span : start + word n - start = word n := X86.Counts.span start n
  rv_steps 9 linked ex room [top, sig, key, first, last, flags, checker, kind, errArg, outArg,
    span, k1, k2]
  rw [X86.Counts.signed (n := n) (by omega)]
  have value : (word n).toNat = n := X86.Counts.value (by omega)
  have hold {f : Nat → Word} (same : f 2 = E.sp ∧ f 3 = r 3 ∧ f 4 = r 4 ∧
      f 8 = versionWord E.version ∧ f 9 = X86.Eval.Consensus.argument E.flags ∧ f 18 = E.sig ∧
      f 19 = E.key ∧ f 20 = E.cell ∧ f 21 = E.err ∧ f 22 = E.out ∧ f 23 = E.checker) :
      HelperHold E f := by
    simpa only [HelperHold, HelperCall.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, kept.1, kept.2.1] using same
  rw [value]
  by_cases short : n ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    refine ⟨_, .refl, hold ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      rfl, by rv_spots, ?_, rfl, first⟩
    simp only [Slots, helperSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 linked ex room [top, shifts (n := n) (by omega)]
    refine ⟨_, .refl, hold ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      rfl, by rv_spots, ?_, by dsimp only; decide, rfl, rfl, by dsimp only; rv_norm [first]⟩
    simp only [Slots, helperSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]

end BtcLean.Impl.ISA.RV64.CoreSpend
