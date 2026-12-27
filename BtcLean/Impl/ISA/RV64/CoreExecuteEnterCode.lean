import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreExecuteCall
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreShaService

/-!
  # The prologue of RV64 ExecuteWitnessScript

  The function saves its arguments and asks for a block that holds the
  headers of the script stack.

  Checked claims:
  * Every argument is in its register or slot.
  * The request is for 24 bytes per row. Without rows there is no request
    and the stack is empty.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {r : Nat → Word}
  {src new out stop : Word} {n : Nat}

/-- The table entry of the stack guard, relative to the function. -/
theorem executeGuard : Piece.start.base + 7042650#64 = guardSlot := by decide

/-- The size of `n` headers as the code computes it. -/
theorem headerBytes (n : Nat) : (word n <<< 1 + word n) <<< 3 = word (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The slots that the prologue writes. -/
def enterSlots : List (Word × Nat) := [(0#64, 16), (32#64, 32), (72#64, 104)]

/-- Show that a chain of stores changes only the listed slots. -/
local macro "enter_spots" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    | with_reducible refine X86.StackReads.spotTop ?_ (by decide)))

/-- Read variables that a step has just written. -/
local macro "enter_cells" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Cells, ExecuteCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [$facts,*, and_self]))

/-- The registers and arguments are saved. Without items the stack is empty,
and a tapscript goes to the scan. Otherwise the outer block is requested. -/
theorem executeEnter (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (top : r 2 = C.sp + 176#64) (kept : ∀ j ∈ CoreSha.saved, r j = C.g j) (link : r 1 = C.back)
    (seen : GuardSeen p m (C.sp - BitVec.ofNat 64 67520) (67520 + 176) C.cell C.guard)
    (r10 : r 10 = src) (r11 : r 11 = word n) (r12 : r 12 = C.script) (r13 : r 13 = C.flags)
    (r14 : r 14 = C.version) (r15 : r 15 = C.checker) (r16 : r 16 = C.exec) (r17 : r 17 = C.err)
    (few : n ≤ 4000000) :
    CheckedArrives p ⟨executeEntry, r, m⟩ fun t =>
      Changes (spots C.sp enterSlots) m t.mem ∧
      Cells t.mem C.sp ((32#64, 8, 0) :: (40#64, 8, 0) :: (48#64, 8, 0) :: C.cells) ∧
      if n = 0 then t.pc = (if C.version = 3#64 then executeEntry + 358 else executeEntry + 230) ∧
        Regs C.main t.regs ∧ t.regs 8 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = executeEntry + 98 ∧
        t.regs 10 = word (24 * n) ∧
        Regs (C.main ++ [(9, src), (20, src + word (24 * n)), (8, word (24 * n))]) t.regs := by
  rw [saved_all] at kept
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have big : (18446744073709551601#64 >>> 1).toNat = 9223372036854775800 := by decide
  have fits : decide (9223372036854775800 < 24 * n) = false := decide_eq_false (by omega)
  have whole := linked
  refine enterPiece .start 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 20 code ex room [top, executeGuard, r10, r11, r12, r13, r14, r15, r16, r17, seen.slot,
    seen.value, headerBytes, big, fits, X86.Counts.value (show 24 * n < 2 ^ 64 by omega),
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap]
  have test : (word (24 * n) == 0#64) = decide (n = 0) := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
    simp
  by_cases none : n = 0
  · rv_steps 1 code ex room [test, none, decide_true, ↓reduceIte]
    refine enterPiece .call 86 (whole.changes (rs := spots C.sp enterSlots) (by enter_spots)
      (room.spots (by decide))) (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    by_cases tap : C.version = 3#64
    · rv_steps 5 code ex room [r14, tap, bne, beq_self_eq_true, Bool.not_true, ↓reduceIte]
      refine ⟨_, .refl, by rv_spots, ?_, by dsimp only; decide, by
        simp [Regs, ExecuteCall.main, ExecuteCall.live, put_apply, k3, k4, r12, r13, r17, tap],
        rfl⟩
      enter_cells [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link]
    · have old : (C.version == 3#64) = false := by simpa using tap
      rv_steps 4 code ex room [r14, old, tap, bne, Bool.not_false, ↓reduceIte]
      refine ⟨_, .refl, by rv_spots, ?_, by dsimp only; decide, by
        simp [Regs, ExecuteCall.main, ExecuteCall.live, put_apply, k3, k4, r12, r13, r17], rfl⟩
      enter_cells [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link]
  · rv_steps 2 code ex room [test, none, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, .refl, by rv_spots, ?_, by dsimp only [HeapService.base]; decide, rfl, rfl, by
      simp [Regs, ExecuteCall.main, ExecuteCall.live, put_apply, k3, k4, r10, r12, r13, r14, r17]⟩
    enter_cells [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link]

end BtcLean.Impl.ISA.RV64.CoreWitness
