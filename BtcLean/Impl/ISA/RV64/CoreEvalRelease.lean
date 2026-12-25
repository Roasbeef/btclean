import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalDupPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalTemp

/-!
  # The release of a temporary vector on RV64

  DUP and HASH160 push a copy of a vector in their frame. After the push
  they release the block of this vector.

  Checked claims:
  * `Stage.release`: the block is released, and the opcode ends.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out t : Word} {E : EvalCall} {r : Nat → Word}
  {mine : List (Word × Nat)} {k n c room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {stack : List (List UInt8)}

/-- The two places where a handler releases its vector: the first
instruction, the slot of the header and the return address. -/
def releasePlaces : List (Word × Word × Word) :=
  [(evalEntry + 4764, 648, evalEntry + 4782), (evalEntry + 1974, 816, evalEntry + 1992)]

/-- The block of the vector goes to operator delete. -/
private theorem releaseCall {free slot back : Word} (place : (free, slot, back) ∈ releasePlaces)
    (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (stop : readLE m (E.sp + slot + 16#64) 8 = t + word c) (r25 : r 25 = t) :
    CheckedArrives p ⟨free, r, m⟩ fun v => v.mem = m ∧ EvalHold E v.regs ∧
      v.pc = (HeapService.delete).base ∧ v.regs 1 = back ∧ v.regs 10 = t ∧
      v.regs 11 = word c := by
  obtain ⟨r2, -⟩ := hold.all
  rw [BitVec.add_assoc] at stop
  simp only [releasePlaces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · replace stop : readLE m (E.sp + 664#64) 8 = t + word c := stop
    refine enterPiece .dup 164 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r2, r25, stop, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩
  · replace stop : readLE m (E.sp + 832#64) 8 = t + word c := stop
    refine enterPiece .hash 344 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r2, r25, stop, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After the release the opcode ends. -/
private theorem releaseBack {free slot back : Word} (place : (free, slot, back) ∈ releasePlaces)
    (linked : Linked p m) :
    CheckedArrives p ⟨back, r, m⟩ fun v => v.mem = m ∧ (∀ j, j ≠ 0 → v.regs j = r j) ∧
      v.pc = evalEntry + 460 := by
  simp only [releasePlaces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine enterPiece .dup 182 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, rfl, by simp +contextual [put_apply], by dsimp only; decide⟩
  · refine enterPiece .hash 362 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, rfl, by simp +contextual [put_apply], by dsimp only; decide⟩

/-- The temporary vector is released, and the opcode ends. -/
theorem Stage.release {free slot back : Word} (fixed : EvalFixed p H lib S base start cell E)
    (place : (free, slot, back) ∈ releasePlaces)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows (scriptBlocks t c))
    (small : c ≤ 520) (stop : readLE u.mem (E.sp + slot + 16#64) 8 = t + word c)
    (site : Releasing E free t c u) (items : stackItems rows = stack)
    (next : Going p H lib post S base start E mine k n stack) : Served p lib post u := by
  obtain ⟨hold, at_⟩ := site
  by_cases none : c = 0
  · rw [ite_eq_left none] at at_
    exact next u old room last out cap rows ⟨at_, hold⟩ items (by simpa [scriptBlocks,
      none] using h)
  rw [ite_eq_right none] at at_
  rw [blocks_some none] at h
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨v, path, same, holdV, pc, link, x10, x11⟩ :=
    releaseCall place linked (fixed.frame.room fixed.ses) hold stop at_.2
  rw [← at_.1] at path
  have even : back.toNat % 2 = 0 := by
    have all : ∀ q ∈ releasePlaces, q.2.2.toNat % 2 = 0 := by decide
    exact all _ place
  refine .code path (Stage.destroy fixed (same ▸ h) ⟨pc, rfl, link, holdV.all.1,
    fun _ _ => rfl⟩ even
    x10 x11 (by omega) fun w siteW _ stage => ?_)
  obtain ⟨z, path, same, regs, pc⟩ :=
    releaseBack (r := w.regs) place (fixed.linked.work fixed.ses stage.work)
  rw [← siteW.pc] at path
  exact .code path (next z old room last out cap rows ⟨pc, (holdV.back siteW).keep fun j mem =>
    regs j (by rintro rfl; simp [evalKept] at mem)⟩ items (same ▸ stage))

end BtcLean.Impl.ISA.RV64.CoreEval
