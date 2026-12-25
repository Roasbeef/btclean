import BtcLean.Impl.ISA.RV64.CoreScriptHashSecondCode

/-!
  # The place of the redeem script on RV64

  VerifyScript takes the redeem script from the top of the stack and makes
  a script object at offset 152 of its frame. A script of up to 28 bytes is
  stored in the object itself. A longer one gets a block from malloc.

  Checked claims:
  * The object is cleared, and malloc gets the length of a long script.
  * Both ways lead to the byte loop with the same registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z top a dst : Word} {l : Nat}

/-- The size word of the script object. -/
def heldSize (l : Nat) : Word := if l ≤ 28 then word l else word (l + 29)

/-- The registers at the start of the byte loop. The script has `l` bytes at
`a`, its header ends at `top`, and its place is `dst`. -/
def VerifyCall.filling (R : VerifyCall) (x y z top a dst : Word) (l : Nat) :
    List (Nat × Word) :=
  R.tried x y z ++ [(11, heldSize l), (12, word l), (13, top), (14, a), (15, dst),
    (16, a + word l)]

/-- The variables during the request. -/
def askCells (top a : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(0#64, 8, word l), (8#64, 8, top), (24#64, 8, a + word l), (32#64, 8, a), (40#64, 8, word l)]

/-- Show that a step keeps the registers around the redeem script. -/
local macro "redeem_kept" : tactic => `(tactic| simp [VerifyCall.tried, VerifyCall.held,
  VerifyCall.live, put_apply])

/-- The header of the top element is loaded and the object is cleared. -/
theorem redeemLoad (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (r13 : r 13 = top) (small : l ≤ 520)
    (read : Span p.readable (top + 18446744073709551592#64) 24)
    (even : (top + 18446744073709551592#64).toNat % 8 = 0)
    (first : readLE m (top + 18446744073709551592#64) 8 = a)
    (last : readLE m (top + 18446744073709551600#64) 8 = a + word l) :
    CheckedArrives p ⟨verifyEntry + 1250, r, m⟩ fun t =>
      Changes (spots R.sp [(0#64, 16), (24#64, 24), (152#64, 32)]) m t.mem ∧
      if l ≤ 28 then t.pc = verifyEntry + 1334 ∧
        Regs (R.filling x y z top a (R.sp + 152#64) l) t.regs
      else Regs (R.tried x y z) t.regs ∧ t.pc = (HeapService.malloc).base ∧
        t.regs 1 = verifyEntry + 1306 ∧ t.regs 10 = word l ∧
          Cells t.mem R.sp (askCells top a l) := by
  have r2 := (triedRegs hold).1
  have r0 := first_access read even 8 (by decide) (by decide)
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  rw [BitVec.add_assoc, show (18446744073709551592#64 : Word) + 8#64 = 18446744073709551600#64 by
    decide] at r8
  refine enterPiece .redeem 202 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 5 code ex room [r2, r13, first, last, X86.Counts.distance,
    X86.Counts.signed (n := l) (by omega)]
  rv_steps 1 code ex room [r2, r13, first, last, X86.Counts.distance,
    X86.Counts.signed (n := l) (by omega), X86.Counts.value (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [r2] 286
    refine ⟨_, .refl, by rv_spots, by dsimp only; decide,
      joinRegs (keepRegs hold (by redeem_kept)) ?_⟩
    simp [Regs, put_apply, heldSize, short, r13]
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 6 code ex room [r2, r13, shifts (n := l) (by omega)]
    refine ⟨_, .refl, by rv_spots, keepRegs hold (by redeem_kept),
      by dsimp only [HeapService.base]; decide, rfl, rfl, ?_⟩
    simp only [Cells, askCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [and_self]

/-- malloc has returned a block. -/
theorem redeemGranted (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (r10 : r 10 = dst) (some : dst ≠ 0) (small : l ≤ 520)
    (long : ¬l ≤ 28) (cells : Cells m R.sp (askCells top a l)) :
    CheckedArrives p ⟨verifyEntry + 1306, r, m⟩ fun t =>
      Changes (spots R.sp [(152#64, 16)]) m t.mem ∧ t.pc = verifyEntry + 1334 ∧
      Regs (R.filling x y z top a dst l) t.regs ∧ readLE t.mem (R.sp + 152#64) 8 = dst := by
  have r2 := (triedRegs hold).1
  simp only [Cells, askCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.add_zero] at cells
  obtain ⟨c0, c8, c24, c32, c40⟩ := cells
  have present : (dst == 0#64) = false := by simpa using some
  refine enterPiece .redeem 258 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, c0, c8, c24, c32, c40, r10, present, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 3 code ex room [r2, CoreEval.addSigned (n := l) (k := 29) (by omega),
    X86.Counts.value (show l + 29 < 2 ^ 64 by omega), show ¬l + 29 ≤ 28 by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, .refl, by rv_spots, by dsimp only; decide,
    joinRegs (keepRegs hold (by redeem_kept)) ?_, by rv_norm [r10]⟩
  simp [Regs, put_apply, heldSize, long]

end BtcLean.Impl.ISA.RV64.CoreScriptHash
