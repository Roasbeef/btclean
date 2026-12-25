import BtcLean.Impl.ISA.RV64.CoreEvalRetopLoaded
import BtcLean.Impl.ISA.RV64.CoreEvalTuckShiftCode
import BtcLean.Impl.ISA.RV64.CoreEvalVectorCopy

/-!
  # The insertion of OP_TUCK with room on RV64

  Checked claims:
  * `tuckRoom`: if the outer block has room, the code copies the vector in
    the frame to a second one, moves the two top headers and writes the
    header of the second copy below them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out head t : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {front : List StackRow} {x y : StackRow} {r : Nat → Word} {u : State} {post : State → Prop}

private def callRaw := isa_region coreRV64EvalScript 3650 20
private def callCode := callRaw.val
private def callSlice : Slice := ⟨3650, callCode, by decide +kernel, _, by decide +kernel,
  callRaw.property⟩

/-- What follows the insertion. The frame still has the first copy. -/
def TuckDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k n : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (front : List StackRow) (x y : StackRow)
    (t : Word) (bytes : List UInt8) : Prop :=
  ∀ v out cap b, Reach E 3864 [(20, third)] v →
    Loaded H S base start E mine k v.mem n old room last out cap
      (front ++ [⟨b, bytes.length, bytes⟩, x, y]) [⟨720#64, t, bytes⟩] [] → Served p lib post v

/-- The slots that the code changes before the call. -/
private abbrev passSlots : List (Word × Nat) := [(864#64, 8), (872#64, 1)]

/-- The code calls the copy function. -/
private theorem tuckAsk (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (r8 : r 8 = E.sp + 720#64) :
    CheckedArrives p ⟨evalEntry + 3650, r, m⟩ (fun t =>
      Changes (spots E.sp passSlots) m t.mem ∧
      Calling E.sp r t.mem coreRV64VectorCopyBase (evalEntry + 3670) t ∧
      t.regs 10 = E.sp + 872#64 ∧ t.regs 11 = E.sp + 720#64) := by
  have r2 := hold.all.1
  refine enterSlice callSlice callCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, r8]
  have link : callSlice.base + 20#64 = evalEntry + 3670#64 := by decide
  refine ⟨_, .refl, by rv_spots, ⟨by dsimp only; decide, rfl, by simp [put_apply, link],
    by simp [put_apply, r2], by simp [saved, put_apply]⟩, by simp [put_apply], by simp [put_apply]⟩

/-- The code after the test copies the vector and moves the headers. -/
theorem tuckRoom (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap (front ++ [x, y])
      [⟨720#64, t, bytes⟩] []) (short : bytes.length ≤ 520) (some : front.length + 2 < cap)
    (hold : EvalHold E u.regs) (pc : u.pc = evalEntry + 3650#64)
    (at_ : head = out + word (24 * front.length)) (r8 : u.regs 8 = E.sp + 720#64)
    (r26 : u.regs 26 = head) (r25 : u.regs 25 = head + 48#64)
    (next : TuckDone p H lib post S base start E mine k n old room last front x y t bytes) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨w, path, keep, call, dst, src⟩ := tuckAsk linked (fixed.frame.room fixed.ses) hold r8
  refine .code path ?_
  have h1 := h.changes (zs := [(720#64, 24)]) fixed keep rfl (by decide) (by decide) (by decide)
  refine h1.copyCall helpers fixed List.mem_cons_self short (by simp [Spare.header]) call
    (by decide) dst src fun v b site h2 => ?_
  have holdV := hold.back site
  have len : (front ++ [x, y]).length = front.length + 2 := by simp
  have body := h2.stage.body fixed
  rw [len] at body
  have headX := h2.stage.headers (i := front.length) (by omega)
  have headY := h2.stage.headers (i := front.length + 1) (by omega)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at headX
  simp only [List.getElem_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left,
    List.getElem_cons_succ, List.getElem_cons_zero] at headY
  rw [Nat.mul_add, ← X86.Counts.add, ← BitVec.add_assoc, ← at_] at headY
  rw [← at_] at headX
  have vec := h2.vecs _ List.mem_cons_self
  have held : RowHeld v.mem ⟨b, bytes.length, bytes⟩ := ⟨le_rfl, by dsimp only; omega, vec.null,
    vec.data⟩
  obtain ⟨z, path, keepZ, one, two, three, end_, siteZ⟩ := tuckShift body some holdV at_
    ((site.kept 26 (by decide)).trans r26) ((site.kept 25 (by decide)).trans r25) headX headY
    ⟨vec.first, vec.last, vec.stop⟩
  rw [← site.pc] at path
  refine .code path (next z out cap b siteZ ?_)
  have h3 : Loaded H S base start E mine k v.mem n old room last out cap (front ++ [x, y])
      [⟨720#64, t, bytes⟩] (scriptBlocks b bytes.length) :=
    ⟨by simpa [Spare.blocks] using h2.stage, fun s own => h2.vecs s (List.mem_cons_of_mem _ own),
      fun s own => h2.slots s (List.mem_cons_of_mem _ own), by simp⟩
  refine h3.retop (j := 3) (os := [(872#64, 24)]) fixed (by omega) (by omega) at_ keepZ (by decide)
    (by simp only [List.forall_mem_singleton, Spare.header]; decide) (by decide) (fun i lt => ?_)
    (fun row mem => ?_) ?_ (by simp) (fun row mem => ?_) ?_
  · match i, lt with
    | 0, _ => simpa [HeaderOf, Three, word] using one
    | 1, _ => exact two
    | 2, _ => exact three
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact held
    · exact h3.stage.holds row (List.mem_append_right _ mem)
  · rw [end_, at_, Nat.mul_add, ← X86.Counts.add, ← BitVec.add_assoc]
    rfl
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact short
    · exact h3.stage.short row (List.mem_append_right _ mem)
  · simp only [rowBlocks, List.flatMap_cons, List.append_nil, StackRow.blocks]
    exact List.perm_append_comm

end BtcLean.Impl.ISA.RV64.CoreEval
