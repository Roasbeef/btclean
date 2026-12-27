import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalFreePart
import BtcLean.Impl.ISA.RV64.CoreEvalMiddleCode
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle
import BtcLean.Impl.ISA.RV64.CoreEvalTuckRoom

/-!
  # OP_TUCK on RV64

  Checked claims:
  * `tuckInsert`: the code after the copy inserts it below the two top
    elements, in the same outer block or in a larger one.
  * `tuckRuns`: OP_TUCK has the result of the reference with at most three
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out t pos : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last bytes : List UInt8} {front : List StackRow} {x y : StackRow}
  {r : Nat → Word} {u : State} {post : State → Prop}

private def growRaw := isa_region coreRV64EvalScript 12478 22
private def growCode := growRaw.val
private def growSlice : Slice := ⟨12478, growCode, by decide +kernel, _, by decide +kernel,
  growRaw.property⟩

private def freeRaw := isa_region coreRV64EvalScript 3864 20
private def freeCode := freeRaw.val
private def freeSlice : Slice := ⟨3864, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The code calls the function for a full stack. -/
private theorem tuckGrow (linked : Linked p m) (hold : EvalHold E r) (r8 : r 8 = E.sp + 720#64)
    (r26 : r 26 = pos) :
    CheckedArrives p ⟨evalEntry + 12478, r, m⟩ (fun t => t.mem = m ∧
      Calling E.sp r t.mem growEntry (evalEntry + 12488) t ∧ t.regs 10 = E.vec ∧
      t.regs 11 = pos ∧ t.regs 12 = E.sp + 720#64) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have link : growSlice.base + 10#64 = evalEntry + 12488#64 := by decide
  refine enterSlice growSlice growCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [r8, r9, r26]
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, rfl, by simp [put_apply, link],
    by simp [put_apply, r2], by simp [saved, put_apply]⟩, by simp [put_apply],
    by simp [put_apply], by simp [put_apply]⟩

/-- After the call the code loads a constant again. -/
private theorem tuckGrown (linked : Linked p m) (hold : EvalHold E r)
    (value : readLE m thirdAt 8 = third) (read : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 12488, r, m⟩ (fun t => t.mem = m ∧
      Reach E 3864 [(20, third)] t) := by
  have at_ : growSlice.base + 2786234#64 = thirdAt := by decide
  refine enterSlice growSlice growCode 10 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex read [at_, value]
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, put_apply]⟩

/-- The insertion with room and without. -/
theorem tuckInsert (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + growth (front ++ [x, y]).length cap) u.mem n old room
      last out cap (front ++ [x, y]) [⟨720#64, t, bytes⟩] [])
    (short : bytes.length ≤ 520) (few : front.length + 2 ≤ 4000256)
    (site : TuckCopied E u)
    (next : TuckDone p H lib post S base start E mine k n old room last front x y t bytes) :
    Served p lib post u := by
  obtain ⟨hold, regs, pc⟩ := site
  have len : (front ++ [x, y]).length = front.length + 2 := by simp
  have fits := h.stage.stack.fits
  have small := h.stage.stack.small
  have last_ := h.stage.stack.last
  have stop := h.stage.stack.stop
  rw [len] at last_ fits
  have second : out + word (24 * (front.length + 2)) - 48#64 = out + word (24 * front.length) := by
    rw [Nat.mul_add, ← X86.Counts.add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have top : out + word (24 * (front.length + 2)) = out + word (24 * front.length) + 48#64 := by
    rw [Nat.mul_add, ← X86.Counts.add, ← BitVec.add_assoc]
  simp only [Regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    last_, second] at regs
  obtain ⟨r25, r26, r8⟩ := regs
  rw [last_, stop] at pc
  by_cases full : front.length + 2 = cap
  · rw [ite_eq_left (by rw [full])] at pc
    rw [growth_full (len.trans full).ge] at h
    obtain ⟨pcU, r, m⟩ := u
    dsimp only at *
    subst pc
    obtain ⟨v, path, mem, call, dst, pos, src⟩ :=
      tuckGrow (fixed.linked.work fixed.ses h.stage.work) hold r8 r26
    refine .code path ?_
    rw [← mem] at h
    refine h.middleCall (i := front.length) fixed List.mem_cons_self short (len.trans full)
      (by omega) (by omega) call (by decide) dst pos src fun w out' cap' a siteW rest => ?_
    rw [insertRow_append] at rest
    obtain ⟨z, path2, memZ, siteZ⟩ := tuckGrown (fixed.linked.work fixed.ses rest.stage.work)
      (hold.back siteW) (fixed.third.now rest.stage.work) fixed.third.read
    rw [← siteW.pc] at path2
    exact .code path2 (next z out' cap' a siteZ (memZ.symm ▸ rest))
  · have differ : out + word (24 * (front.length + 2)) ≠ out + word (24 * cap) := by
      have := X86.Counts.differ (out + word (24 * (front.length + 2)))
        (n := 24 * (cap - (front.length + 2))) (by omega) (by omega)
      rw [BitVec.add_assoc, X86.Counts.add] at this
      rw [show 24 * (front.length + 2) + 24 * (cap - (front.length + 2)) = 24 * cap by omega]
        at this
      exact fun eq => by simp [eq] at this
    rw [ite_eq_right differ] at pc
    exact tuckRoom helpers fixed (h.less (k := k + 1) (by omega)) short (by omega) hold pc rfl r8
      r26 (r25.trans top) next

private theorem tuckFree : FreeEnter (fun E _ _ => Reach E 3864 [(20, third)]) 3884 3884 720#64
    [(20, third)] := by
  free_read freeSlice freeCode 0 1 2

/-- OP_TUCK. -/
theorem tuckRuns : StackGrows 3 0x7d := by
  refine StackGrows.shuffle .tuck 2 (pc := 3512) tuckFew (by decide)
    (by decide +kernel) (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post helpers _ fixed
    h site size few done
  match mid, size with
  | [a, b], _ => ?_
  have result := done (stackItems (front ++ [b, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b]).length) + 1)
    (by unfold wide; omega)
  have shortB := h.short b (by simp)
  have size_ : (front ++ [a, b]).length = front.length + 1 + 1 := by simp
  obtain ⟨v, path, same, site⟩ := tuckStart size_ (by omega) (h.body fixed) site
  refine .code path ?_
  rw [← same] at h
  refine h.loaded.save (slot := 720#64) fixed (.row (row := b) (front.length + 1) (by simp)) shortB
    (by decide) (by simp) (tuckSave rfl size_ shortB site) fun v t site h _ => ?_
  refine tuckInsert helpers fixed (h.ready (by simp)) shortB (by simp at few; omega) site
    fun v out cap x site h => ?_
  refine tuckFree.free FreeBack.here (by decide) (by simp [saved]) fixed h shortB site
    fun v site h => ?_
  exact Checking.counted fixed h.stage site.1 (site.2 (20, third) (by simp))
    (by simpa [stackItems] using result)

end BtcLean.Impl.ISA.RV64.CoreEval
