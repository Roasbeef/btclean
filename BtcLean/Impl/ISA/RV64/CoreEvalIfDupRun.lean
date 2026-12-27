import BtcLean.Impl.ISA.RV64.CoreEvalFreePart
import BtcLean.Impl.ISA.RV64.CoreEvalFullCode
import BtcLean.Impl.ISA.RV64.CoreEvalIfDupTest
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle

/-!
  # OP_IFDUP on RV64

  Checked claims:
  * `ifDupRuns`: OP_IFDUP has the result of the reference with at most three
    requests for storage. With an empty stack it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)
open CoreSpend

set_option maxRecDepth 65536

private def freeRaw := isa_region coreRV64EvalScript 2888 32
private def freeCode := freeRaw.val
private def freeSlice : Slice := ⟨2888, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The start of the release. X16 has the address of the copy and X20 its
size. -/
private def Releasing (E : EvalCall) (ptr : Word) (len : Nat) : State → Prop :=
  Reach E 2900 [(16, ptr), (20, word len)]

private theorem ifDupFree : FreeEnter Releasing 460 2916 600#64 [] := by
  intro p E ptr len u site linked room first stop null
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  refine enterSlice freeSlice freeCode 12 linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have zero : ptr = 0#64 := null.mp none
    subst zero
    rv_steps 1 code ex linked [regs, beq_self_eq_true]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept])⟩, by simp [Regs]⟩
  · have full : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps 2 code ex linked [regs, full]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨hold.keep (by simp [evalKept, put_apply]), by simp [Regs],
      by decide, rfl, rfl, rfl⟩

private theorem ifDupFreed : FreeBack 2916 460 [] := by
  rv_free_back freeSlice freeCode 28

/-- After the push the code reads the header of the copy again. -/
private theorem ifDupReload {p : Permissions} {E : EvalCall} {ptr : Word} {len : Nat}
    {r : Nat → Word} {m : Memory} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (first : readLE m (E.sp + 600#64) 8 = ptr)
    (stop : readLE m (E.sp + 600#64 + 16#64) 8 = ptr + word len) :
    CheckedArrives p ⟨evalEntry + 2888#64, r, m⟩ fun t =>
      t.mem = m ∧ Releasing E ptr len t := by
  have r2 := hold.all.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at stop
  refine enterSlice freeSlice freeCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, first, stop, X86.Counts.distance] 12
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, put_apply]⟩

/-- OP_IFDUP. -/
theorem ifDupRuns : StackGrows 3 0x73 := by
  refine StackGrows.shuffle .ifDup 1 (pc := 2708) ifDupFew (by decide) (by decide +kernel)
    (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post helpers _ fixed
    h site size few done
  match mid, size with
  | [row], _ => ?_
  replace h := h.less (k := k + (2 + share (front ++ [row]).length) + 1)
    (by unfold wide; omega)
  have short := h.short row (by simp)
  have result := done (if castToBool row.bytes then row.bytes :: stackItems (front ++ [row])
    else stackItems (front ++ [row])) (by
      simp only [stackItems, List.reverse_append, List.map_append]
      simp [Script.Interpreter.shuffle])
  have size_ : (front ++ [row]).length = front.length + 1 := by simp
  have room_ := fixed.frame.room fixed.ses
  obtain ⟨v, path, same, site⟩ := ifDupStart size_ (h.body fixed) site
  refine .code path ?_
  rw [← same] at h
  refine h.loaded.save (slot := 600#64) fixed (.row (row := row) front.length (by simp)) short
    (by decide) (by simp) (ifDupSave rfl size_ short site) fun v t site h _ => ?_
  have vec := h.vecs _ List.mem_cons_self
  have freed (v : State) (k' : Nat) (out : Word) (cap : Nat) (rows : List StackRow)
      (site : Releasing E t row.bytes.length v)
      (h : Loaded H S base start E mine (k + k') v.mem n old room last out cap rows
        [⟨600#64, t, row.bytes⟩] [])
      (items : stackItems rows = if castToBool row.bytes then
        row.bytes :: stackItems (front ++ [row]) else stackItems (front ++ [row])) :
      Served p lib post v := by
    refine ifDupFree.free ifDupFreed (by decide) (by simp) fixed h short site fun v site h => ?_
    exact result.going fixed v _ _ _ _ _ _ site.1 items h.stage.fewer
  obtain ⟨w, path, memW, hold, test⟩ := ifDupTest (data := t) (bytes := row.bytes)
    (fixed.linked.work fixed.ses h.stage.work) site
    (by simpa [BitVec.add_assoc] using vec.last) short
    (fun some => ((h.source fixed (src := E.sp + 600#64) (a := t) (bytes := row.bytes)
      (.inr ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩) short).2.2.2 some).1) vec.data
  refine .code path ?_
  rw [← memW] at h
  by_cases yes : castToBool row.bytes
  · simp only [yes, ↓reduceIte] at test
    obtain ⟨pc, link, dst, src⟩ := test
    refine (h.ready (by simp)).pushCall helpers fixed List.mem_cons_self short (by simp; omega)
      ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ (by decide) dst src
      fun z out' cap' a siteZ h2 => ?_
    have vec2 := h2.vecs _ List.mem_cons_self
    obtain ⟨x, pathX, memX, siteX⟩ := ifDupReload (fixed.linked.work fixed.ses h2.stage.work)
      room_ (hold.back siteZ) vec2.first vec2.stop
    rw [← siteZ.pc] at pathX
    refine .code pathX (freed x 0 _ _ _ siteX (memX.symm ▸ h2) ?_)
    simp [stackItems, yes]
  · simp only [yes, Bool.false_eq_true, ↓reduceIte] at test
    exact freed w _ _ _ _ ⟨⟨test.1, hold⟩, test.2⟩ h (by simp [yes])

end BtcLean.Impl.ISA.RV64.CoreEval
