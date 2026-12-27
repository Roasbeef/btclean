import BtcLean.Impl.ISA.RV64.CoreEvalDropSite
import BtcLean.Impl.ISA.RV64.CoreEvalPickOperand
import BtcLean.Impl.ISA.RV64.CoreEvalRollCode

/-!
  # OP_ROLL on RV64

  Checked claims:
  * `rollErase`: the loop removes one element of the stack and releases its
    block. The copy in the frame stays as it is.
  * `rollRuns`: OP_ROLL has the result of the reference with at most three
    requests for storage. If an element is missing or the number is out of
    range it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rest front tail : List StackRow} {vs : List Spare}
  {row gap : StackRow} {u : State} {post : State → Prop}

/-- The loop moves all headers after `gap` down by one place. The last header
is then empty. -/
private theorem rollLoop (fixed : EvalFixed p H lib S base start cell E)
    (next : ∀ v m, Loaded H S base start E mine k v.mem n old room last out cap
        (m ++ [noRow]) vs [] → m = front ++ rest →
      Rolled E (nextPlace out (m ++ [noRow])) v → Served p lib post v)
    (some : rest ≠ [])
    (h : Loaded H S base start E mine k u.mem n old room last out cap (front ++ gap :: rest) vs [])
    (site : Reach E 12240 (rollRegs out (front.length + 1) rest.length) u) :
    Served p lib post u := by
  induction rest generalizing front gap u with
  | nil => exact absurd rfl some
  | cons head tail ih =>
    have fits := h.stage.stack.fits
    have small := h.stage.stack.small
    simp only [List.length_append, List.length_cons] at fits
    refine h.move rollMove (by decide) fixed (i := front.length) (q := 1) one_pos
      (by simp) site (by simp [rollRegs, saved]) (by simp [rollRegs]) fun v h site => ?_
    have moved := move_append (front := front) (rest := gap :: head :: tail) (row := noRow) (i := 0)
      (q := 1) (by simp)
    simp only [Nat.add_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_zero, List.set_cons_succ] at moved
    rw [moved] at h
    have body := h.stage.body fixed
    simp only [List.length_append, List.length_cons] at body
    obtain ⟨x, path, same, arrived⟩ := rollNext (n := tail.length) body (by omega) site
    refine .code path ?_
    rw [← same] at h
    by_cases none : tail.length = 0
    · rw [ite_eq_left none] at arrived
      obtain rfl := List.length_eq_zero_iff.mp none
      exact next x (front ++ [head]) (by simpa using h) rfl (by simpa [nextPlace] using arrived)
    · rw [ite_eq_right none] at arrived
      refine ih (front := front ++ [head]) (gap := noRow) (u := x) (fun v m h eq => ?_)
        (fun eq => none (by rw [eq]; rfl)) (by simpa using h) (by simpa using arrived)
      exact next v m h (by simpa using eq)

/-- The code removes one element and releases its block. -/
theorem rollErase (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap (front ++ row :: tail) vs [])
    (site : Reach E 12212 ((25, nextPlace out (front ++ row :: tail)) :: pickKeep tail.length) u)
    (next : ∀ v, Loaded H S base start E mine k v.mem n old room last out cap (front ++ tail) vs
        [] → Reach E 8742 [(25, readLE v.mem (E.vec + 8#64) 8), (20, third)] v →
      Served p lib post v) : Served p lib post u := by
  have size : (front ++ row :: tail).length = front.length + 1 + tail.length := by
    simp
    omega
  -- the last header leaves the stack
  have leave {v : State} {m : List StackRow} {z : StackRow}
      (h : Loaded H S base start E mine k v.mem n old room last out cap (m ++ [z]) vs [])
      (eq : m = front ++ tail) (at_ : Rolled E (nextPlace out (m ++ [z])) v) :
      Served p lib post v := by
    obtain ⟨header, -, -, source, -, -⟩ := h.stage.top fixed
    have body := h.stage.body fixed
    subst eq
    have place : nextPlace out (front ++ tail ++ [z]) = nextPlace out (front ++ tail) + 24#64 := by
      rw [nextPlace, nextPlace, List.length_append, List.length_singleton, BitVec.add_assoc]
      exact congrArg (out + ·) (X86.Counts.add _ 24).symm
    rw [place] at at_
    refine h.removed (vals := [(20, third)])
      (Q := fun t => t.pc = evalEntry + 8742#64 ∧ t.regs 25 = nextPlace out (front ++ tail)) fixed
      (by decide) (by simp [saved]) (rollPop body.linked at_ body.writeVec body.evenVec source
        (place_even h.stage.even _) (h.stage.topVec fixed) header.first header.stop) ?_ ?_
    · intro t there hold regs h
      refine next t h ⟨⟨there.1, hold⟩, List.forall_mem_cons.mpr ⟨?_, regs⟩⟩
      exact there.2.trans h.stage.stack.last.symm
    · intro t pc hold regs h
      obtain ⟨pcT, q, m'⟩ := t
      dsimp only at *
      subst pc
      obtain ⟨y, path, same, site⟩ := rollBack (h.stage.body fixed) hold regs
      rw [← same] at h site
      exact .code path (next y h site)
  have body := h.stage.body fixed
  rw [size] at body
  rw [nextPlace, size] at site
  obtain ⟨v, path, same, arrived⟩ := rollEnter body site
  refine .code path ?_
  rw [← same] at h
  by_cases none : tail.length = 0
  · rw [ite_eq_left none] at arrived
    obtain rfl := List.length_eq_zero_iff.mp none
    exact leave (m := front) (z := row) h (by simp) (by simpa [nextPlace] using arrived)
  · rw [ite_eq_right none] at arrived
    exact rollLoop fixed (fun x m h eq at_ => leave h eq at_)
      (fun eq => none (by rw [eq]; rfl)) h arrived

/-- OP_ROLL. -/
theorem rollRuns : StackGrows 3 0x7a := by
  refine StackGrows.pickOrRoll (roll := true) (by decide +kernel) (fun _ _ _ _ => rfl) ?_
  intro p H lib S base start cell E mine k n old room last out cap front tail row u post fixed h
    site opcode few done
  have short := h.stage.short row (by simp)
  have size : (front ++ row :: tail).length = front.length + (tail.length + 1) := by simp
  refine h.save (slot := 696#64) fixed (.row (row := row) front.length (by simp)) short (by decide)
    (by simp) (pickSave (Nat.succ_pos tail.length) rfl size short site) fun v t site h op => ?_
  obtain ⟨w, path, same, site⟩ := pickTurn (roll := true) (h.stage.body fixed) site
    (op.trans opcode)
  refine .code path ?_
  rw [← same] at h
  refine rollErase fixed h site fun v h site => ?_
  exact pickPushed fixed (h.ready (by simp; omega)) short (by simp; omega) site done

end BtcLean.Impl.ISA.RV64.CoreEval
