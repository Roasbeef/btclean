import BtcLean.Impl.ISA.RV64.CoreScriptHashBlock
import BtcLean.Impl.ISA.RV64.CoreScriptHashElement
import BtcLean.Impl.ISA.RV64.CoreScriptHashPush

/-!
  # The place of the redeem script on RV64

  Checked claims:
  * A script of up to 28 bytes stays in the object on the stack, and a
    longer one gets a block from malloc.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval (Regs)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' dst a top x y z : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop}

/-- The block of a script with `l` bytes at `dst`. -/
def heldBlocks (dst : Word) (l : Nat) : List (Word × Nat) := if l ≤ 28 then [] else [(dst, l)]

/-- The variables once the place of the script is known. -/
def placeCells (R : VerifyCall) (dst : Word) (l : Nat) : List (Word × Nat × Word) :=
  (if l ≤ 28 then [] else [(152#64, 8, dst)]) ++ testCells R

/-- The slots of the variables during the request. -/
private theorem ask_slots : cellSlots (askCells top a l ++ testCells R) =
    [(0#64, 8), (8#64, 8), (24#64, 8), (32#64, 8), (40#64, 8)] ++ cellSlots (testCells R) := rfl

/-- They lie above the scratch space. -/
private theorem askAbove : Above (askCells top a l ++ testCells R) := by
  unfold Above
  rw [ask_slots, test_slots]
  decide

/-- The end of a stack is one header above the last element. -/
theorem lastHeader (a : Word) (init : List StackRow) (row : StackRow) :
    a + word (24 * (init ++ [row]).length) + 18446744073709551592#64 =
      a + word (24 * init.length) := by
  rw [List.length_append, List.length_singleton, Nat.mul_add, ← X86.Counts.add, BitVec.add_assoc,
    BitVec.add_assoc]
  exact congrArg (a + ·) (BitVec.add_zero _)

/-- The place for the top element is chosen. -/
theorem placeScript (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem (testCells R) out' cap'
      (init ++ [row]) out cap rows [])
    (site : VerifySite (R.swapped x y z (out' + word (24 * (init ++ [row]).length)))
      (verifyEntry + 1250) u)
    (next : ∀ v dst, VerifySite (R.filling x y z (out' + word (24 * (init ++ [row]).length))
        row.ptr dst row.bytes.length) (verifyEntry + 1334) v →
      (row.bytes.length ≤ 28 → dst = R.sp + 152#64) →
      VerifyStage H S base start R mine k v.mem (placeCells R dst row.bytes.length)
        out' cap' (init ++ [row]) out cap rows (heldBlocks dst row.bytes.length) →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨read, first, last, small, -, -⟩ := h.element fixed (i := init.length) (by simp)
  simp only [List.getElem_concat_length] at first last small
  have below := lastHeader out' init row
  have even : (out' + word (24 * init.length)).toNat % 8 = 0 := by
    have := h.even
    have := h.stack.fits
    have := h.stack.small
    rw [List.length_append, List.length_singleton] at *
    rw [BitVec.toNat_add, X86.Counts.value (by omega)]
    omega
  generalize top_eq : out' + word (24 * (init ++ [row]).length) = top at *
  rw [← below] at read first last even
  rw [BitVec.add_assoc, show (18446744073709551592#64 : Word) + 8#64 = 18446744073709551600#64
    by decide] at last
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1250 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, keep, rest⟩ := redeemLoad (fixed.linked.work fixed.ses h.work) room
    (headRegs hold) (hold (13, top) (by simp [VerifyCall.swapped])) small read even first last
  refine .code path ?_
  have base_ := h.cells.changes keep (spots_apart (by rw [test_slots]; decide))
  by_cases short : row.bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    refine next t (R.sp + 152#64) ⟨rest.1, rest.2⟩ (fun _ => rfl) ?_
    rw [placeCells, heldBlocks, ite_eq_left short, ite_eq_left short]
    exact (h.changes fixed keep (by decide) (by decide) base_).fewer
  · rw [ite_eq_right short] at rest
    obtain ⟨regs, pc, link, count, cells⟩ := rest
    have h1 := h.changes (news := askCells top row.ptr row.bytes.length ++ testCells R) fixed keep
      (by decide) (by decide) fun v mem => (List.mem_append.mp mem).elim (cells v) (base_ v)
    refine h1.request fixed askAbove ⟨pc, rfl, link, (triedRegs regs).1, fun _ _ => rfl⟩
      (by decide) count (by omega) (le_trans small (by decide)) fun v site some h2 => ?_
    have regsV := backRegs regs site (by
      simp [VerifyCall.tried, VerifyCall.held, VerifyCall.live, CoreSha.saved])
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 1306 := site.pc
    dsimp only at *
    obtain ⟨w, path2, keep2, pcW, regsW, cell⟩ := redeemGranted
      (fixed.linked.work fixed.ses h2.work) room regsV rfl some small short
      fun v mem => h2.cells v (List.mem_append_left _ mem)
    have rest : Cells m1 R.sp (testCells R) := fun v mem => h2.cells v (List.mem_append_right _ mem)
    refine .code path2 (next w (g 10) ⟨pcW, regsW⟩ (fun le => absurd le short) ?_)
    rw [placeCells, heldBlocks, ite_eq_right short, ite_eq_right short]
    refine h2.changes fixed keep2 (by decide) (by decide) (List.forall_mem_cons.mpr ⟨cell,
      rest.changes keep2 (spots_apart (by rw [test_slots]; decide))⟩)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
