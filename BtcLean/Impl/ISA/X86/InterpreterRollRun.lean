import BtcLean.Impl.ISA.X86.InterpreterDropSite
import BtcLean.Impl.ISA.X86.InterpreterPickOperand
import BtcLean.Impl.ISA.X86.InterpreterRollCode

/-!
  # OP_ROLL on x86-64

  Checked claims:
  * `rollRuns`: OP_ROLL has the result of the reference with at most three
    requests for storage. If an element is missing or the number is out of
    range it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base init : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rest front tail : List StackRow} {vs : List Spare}
  {row gap : StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The loop moves all headers after `gap` down by one place. The last header
is then empty. -/
private theorem rollLoop (fixed : EvalFixed p H lib S base init fs E)
    (next : ∀ v m, Loaded H S base init E mine k v.mem n old room last out cap
        (m ++ [noRow]) vs [] → m = front ++ rest →
      Rolled g fs E.sp (nextPlace out (m ++ [noRow])) v.mem v →
      v.directionFlag = false → Served p lib post v) (frame : g 5 = E.sp + 1840#64)
    (some : rest ≠ [])
    (h : Loaded H S base init E mine k u.mem n old room last out cap (front ++ gap :: rest) vs [])
    (site : Reached fs E.sp (rollRegs g E.vec out (front.length + 1) rest.length) 13423 u.mem u)
    (z0 : u.regs 16 = 0#64) (z1 : u.regs 17 = 0#64) (df : u.directionFlag = false) :
    Served p lib post u := by
  induction rest generalizing front gap u with
  | nil => exact absurd rfl some
  | cons head tail ih =>
    have fits := h.stage.stack.fits
    have small := h.stage.stack.small
    simp only [List.length_append, List.length_cons] at fits
    refine h.move rollMove rollBack (by decide) fixed (i := front.length) (q := 1) one_pos
      (by simp) site (by simp [rollRegs, put_apply]) z0 z1 df fun v h site z0 z1 df => ?_
    have moved := move_append (front := front) (rest := gap :: head :: tail) (row := noRow) (i := 0)
      (q := 1) (by simp)
    simp only [Nat.add_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_zero, List.set_cons_succ] at moved
    rw [moved] at h
    have body := h.stage.body fixed
    simp only [List.length_append, List.length_cons] at body
    obtain ⟨pc, r, f, m, fsU⟩ := v
    obtain ⟨pcE, tls, top, kept, -⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, x, path, arrived⟩ := rollNext (f := f) (fs := fsU) (n := tail.length) body top frame
      kept (by omega) z0 z1
    refine .code path ?_
    have dfX := path.direction.trans df
    by_cases none : tail.length = 0
    · rw [ite_eq_left none] at arrived
      obtain rfl := List.length_eq_zero_iff.mp none
      have same : x.mem = m := arrived.2.2.2.2.2.2
      refine next x (front ++ [head]) (by rw [same]; simpa using h) rfl ?_ dfX
      rw [same]
      simpa [nextPlace] using arrived
    · rw [ite_eq_right none] at arrived
      obtain ⟨siteX, z0, z1⟩ := arrived
      refine ih (front := front ++ [head]) (gap := noRow) (u := x) (fun v m h eq => ?_)
        (fun eq => none (by rw [eq]; rfl)) (by rw [siteX.mem]; simpa using h) ?_ z0 z1 dfX
      · exact next v m h (by simpa using eq)
      · exact ⟨siteX.pc, siteX.tls, siteX.top, by simpa using siteX.kept, rfl⟩

/-- The code removes one element and releases its block. -/
theorem rollErase (fixed : EvalFixed p H lib S base init fs E)
    (h : Loaded H S base init E mine k u.mem n old room last out cap (front ++ row :: tail) vs [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 13364) u)
    (place : u.regs 13 = nextPlace out (front ++ row :: tail))
    (index : u.regs 3 = word tail.length)
    (next : ∀ v, Loaded H S base init E mine k v.mem n old room last out cap (front ++ tail) vs
        [] → EvalSite fs E (evalEntry + BitVec.ofNat 64 13098) v →
      v.regs 13 = nextPlace out (front ++ tail) → Served p lib post v) : Served p lib post u := by
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have room' := fixed.frame.room fixed.ses (by decide)
  have size : (front ++ row :: tail).length = front.length + 1 + tail.length := by
    simp
    omega
  have frameU := site.frame
  have scriptU := site.script
  -- the last header leaves the stack
  have leave {v : State} {m : List StackRow} {z : StackRow}
      (h : Loaded H S base init E mine k v.mem n old room last out cap (m ++ [z]) vs [])
      (eq : m = front ++ tail)
      (at_ : Rolled u.regs fs E.sp (nextPlace out (m ++ [z])) v.mem v)
      (df : v.directionFlag = false) : Served p lib post v := by
    obtain ⟨header, -, -, source, apart, -⟩ := h.stage.top fixed
    obtain ⟨pcE, tls, top, frame, script, r13, -⟩ := at_
    obtain ⟨pc, r, f, m', fsV⟩ := v
    dsimp only at *
    subst pcE tls eq
    refine h.removed fixed df (rollPop (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.stage.work) room' top (frame.trans frameU)
      (h.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec writeVec ?_ source
      (h.stage.topVec fixed) header.first header.stop) fun t dfT there h => ?_
    · rw [r13, nextPlace, nextPlace, List.length_append, List.length_singleton, BitVec.add_assoc]
      exact congrArg (out + ·) (Counts.add _ 24).symm
    · obtain ⟨pcT, tlsT, topT, frameT, scriptT, t13⟩ := there
      exact next t h ⟨pcT, topT, frameT, scriptT.trans (script.trans scriptU), tlsT, dfT⟩ t13
  have body := h.stage.body fixed
  rw [size] at body
  rw [nextPlace, size] at place
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, arrived⟩ := rollEnter (f := f) (fs := fsU) body top frame index place
  refine .code path ?_
  have dfV := path.direction.trans df
  by_cases none : tail.length = 0
  · rw [ite_eq_left none] at arrived
    obtain rfl := List.length_eq_zero_iff.mp none
    have same : v.mem = m := arrived.2.2.2.2.2.2
    refine leave (m := front) (z := row) (by rw [same]; exact h) (by simp) ?_ dfV
    rw [same]
    simpa [nextPlace] using arrived
  · rw [ite_eq_right none] at arrived
    obtain ⟨siteV, z0, z1⟩ := arrived
    exact rollLoop fixed (g := r) (fun x m h eq at_ df => leave h eq at_ df) frame
      (fun eq => none (by rw [eq]; rfl)) (by rw [siteV.mem]; exact h)
      { siteV with mem := rfl } z0 z1 dfV

/-- OP_ROLL. -/
theorem rollRuns : StackGrows 3 0x7a := by
  refine StackGrows.pickOrRoll (roll := true) (by decide) (fun _ _ _ _ => rfl) ?_
  intro p H lib S base start fs E mine k n old room last out cap front tail row u post fixed h site
    ready cell few done
  have short := h.stage.short row (by simp)
  refine (SaveSite.of (pickFirst (Nat.succ_pos tail.length)) pickFirstGot
    (pickFirstHold (Nat.succ_pos _)) pickFirstBack rollFirstFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)) fixed h rfl (Nat.zero_le _)
    (by simp) site ready cell fun v t h site at_ => ?_
  refine rollErase fixed h site at_.1 at_.2 fun v h site r13 => ?_
  exact pickPushed fixed (h.ready (by simp; omega)) short (by simp; omega) site r13 done

end BtcLean.Impl.ISA.X86.Interpreter
