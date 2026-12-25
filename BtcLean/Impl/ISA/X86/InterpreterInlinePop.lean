import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # Removals of the top element inside a handler on x86-64

  The arithmetic opcodes contain six copies of the code that removes the top
  element. Some of them read the ends of the stack again after the release,
  and some of them do not.

  Checked claims:
  * Every such copy that stores the new end and releases the block leaves the
    stack with one element less.
  * The slots of the frame that hold numbers keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out vec sp head a : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n c room cap : Nat} {last : List UInt8} {rows : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {Q : State → Prop}

/-- The code after a removal: `Q` holds at once when there is no block to
release, and otherwise after the call of `operator delete`. -/
def Removal (p : Permissions) (sp fs vec out head a : Word) (c : Nat) (Q : State → Prop)
    (u : State) : Prop :=
  CheckedArrives p u (fun t => ∃ heap, Changes [(vec + 8#64, 8)] u.mem heap ∧
    readLE heap (vec + 8#64) 8 = head ∧
    if a = 0 then Q t ∧ t.mem = heap
    else ∃ g back, Calling sp fs g heap (HeapService.delete).base back t ∧ back.toNat < 2 ^ 47 ∧
      t.regs 7 = a ∧ t.regs 6 = word c ∧
      ∀ v, CallSite sp fs g back v → Linked p v.mem → readLE v.mem (sp + 160#64) 8 = vec →
        readLE v.mem vec 8 = out → readLE v.mem (vec + 8#64) 8 = head →
        CheckedArrives p v (fun t => Q t ∧ t.mem = v.mem))

/-- The top element is removed. -/
theorem Stage.removed (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (df : u.directionFlag = false)
    (code : Removal p E.sp fs E.vec out (nextPlace out rows) row.ptr row.cap Q u)
    (next : ∀ t, t.directionFlag = false → Q t →
      (∀ o i, Quiet [] o i → readLE t.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t) :
    Served p lib post u := by
  by_cases null : row.ptr = 0
  · obtain ⟨-, t, path, heap, keep, ended, rest⟩ := code
    rw [ite_eq_left null] at rest
    obtain ⟨q, rfl⟩ := rest
    obtain ⟨header, -⟩ := h.top fixed
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, header.null.mpr null, scriptBlocks_none]
    have dropped := h.drop (os := []) fixed keep (by simp) (by simp) ended
    rw [empty, List.nil_append] at dropped
    refine .code path (next t (path.direction.trans df) q (fun o i quiet => ?_) dropped)
    exact keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr
      ((fixed.apart.mono (E.slot o i quiet.1)).mono_right (vecEnd E)).symm))
  · obtain ⟨safe, t, path, heap, keep, ended, rest⟩ := code
    rw [ite_eq_right null] at rest
    obtain ⟨g, back, call, user, dst, count, after⟩ := rest
    refine h.popped (os := []) (g := g) (back := back) (Q := Q) fixed df user (by simp)
      (by simp) ⟨safe, t, path, heap, keep, ended, by rw [ite_eq_right null]; exact
        ⟨call, dst, count⟩⟩ next fun v site quiet stage => ?_
    obtain ⟨-, w, path2, q, same⟩ := after v site (fixed.linked.work fixed.ses stage.work)
      (stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) stage.stack.first
      stage.stack.last
    exact .code path2 (next w (path2.direction.trans site.direction) q
      (fun o i ok => by rw [same]; exact quiet o i ok) (same ▸ stage))

end BtcLean.Impl.ISA.X86.Interpreter
