import BtcLean.Impl.ISA.X86.ScriptHashEndCode
import BtcLean.Impl.ISA.X86.ScriptHashFreeCode
import BtcLean.Impl.ISA.X86.ScriptHashFreeRow

/-!
  # The release loops of VerifyScript on x86-64

  Checked claims:
  * All elements of the copy and its outer block are released.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs cur code value out stop : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k : Nat} {rest others : List StackRow}
  {row : StackRow} {one two : Word × Nat} {vals : List (Word × Nat × Word)}
  {u : State} {post : State → Prop}

/-- The registers during the release: the result and the bounds of the stack. -/
def CloseSite (fs : Word) (R : VerifyCall) (value out stop pc : Word) (v : State) : Prop :=
  v.pc = pc ∧ v.fsBase = fs ∧ v.directionFlag = false ∧ v.regs 4 = R.sp ∧
  v.regs 5 = R.sp + 752#64 ∧ v.regs 12 = value ∧ v.regs 13 = out ∧ v.regs 3 = stop

/-- The difference of the two bounds of a block. -/
theorem blockSize (a : Word) (n : Nat) : a + word n - a = word n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- The first header can be read. -/
theorem ReleaseState.header
    (h : ReleaseState H S base start R mine k m vals one cur (row :: rest) two others code)
    (fixed : VerifyFixed p H lib S base start fs R) : UserSpan p.readable cur 24 := by
  have room := h.room
  rw [List.length_cons] at room
  refine fixed.ses.readable h.state.work (r := (cur, 24)) ⟨one, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_))),
    (Part.head (by rw [List.length_cons]; omega)).trans h.inside⟩ (by simp)
  rw [blocks_some (by omega)]
  exact List.mem_singleton_self _

/-- The end is reached exactly after the last element. -/
theorem lastElement (n : Nat) (small : n < 2 ^ 24) :
    (cur + word (24 * (n + 1)) = cur + 24#64) ↔ n = 0 := by
  rw [BitVec.add_right_inj, show (24#64 : Word) = word 24 from rfl, ← BitVec.toNat_inj,
    Counts.value (by omega), Counts.value (by omega)]
  omega

/-- A store to the slot at 88 adds one variable. -/
theorem ReleaseState.spill
    (h : ReleaseState H S base start R mine k m vals one cur rest two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (gap : ∀ z ∈ cellSlots vals, SlotsApart (88#64, 8) z) (w : Word) :
    ReleaseState H S base start R mine k (storeLE 8 m (R.sp + 88#64) w)
        ((88#64, 8, w) :: vals) one cur rest two others code ∧
      Above ((88#64, 8, w) :: vals) := by
  have keep : Changes (spots R.sp [(88#64, 8)]) m (storeLE 8 m (R.sp + 88#64) w) :=
    StackReads.spot .refl _ (by decide)
  have own : H.Keeps ([] ++ spots R.sp [(88#64, 8)]) m (storeLE 8 m (R.sp + 88#64) w) :=
    .changes keep fun r mem => h.state.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(88#64, 8)]) (by decide) r mem).trans fixed.frame.inside⟩
  have kept := h.state.kept (rs := []) (os := [(88#64, 8)]) fixed own (by simp)
    (by simpa using gap) fun z mem => (above z mem).2.2
  refine ⟨h.frame fixed own (by decide) (h.state.changes (rs := []) (os := [(88#64, 8)])
    fixed keep (by simp)
    (by decide) ?_), ?_⟩
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact StackReads.eight ..
    · exact kept v mem
  · intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      decide
    · exact above z mem

/-- One turn of the loop over the copy. -/
private theorem closeCopyRow (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one cur (row :: rest) two others code)
    (above : Above vals) (last : (88#64, 8, cur + word (24 * (rest.length + 1))) ∈ vals)
    (site : CloseSite fs R value out stop (verifyEntry + 672) u) (r14 : u.regs 14 = one.1)
    (r15 : u.regs 15 = cur)
    (next : ∀ v, CloseSite fs R value out stop
      (if rest = [] then verifyEntry + 705 else verifyEntry + 672) v → v.regs 14 = one.1 →
      v.regs 15 = cur + 24#64 →
      ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others code →
      Served p lib post v) : Served p lib post u := by
  have room := h.room
  have small := h.small
  rw [List.length_cons] at room
  have test : (cur + word (24 * (rest.length + 1)) = cur + 24#64) ↔ rest = [] :=
    (lastElement rest.length (by omega)).trans List.length_eq_zero_iff
  have stack := fixed.frame.room fixed.ses (by decide)
  have at_ := h.here 0 (Nat.zero_lt_succ _)
  simp only [List.getElem_cons_zero, Nat.mul_zero, word, BitVec.add_zero]
    at at_
  -- after the element the pointer moves on
  have step (v : State) (site : CloseSite fs R value out stop (verifyEntry + 692) v)
      (v14 : v.regs 14 = one.1) (v15 : v.regs 15 = cur)
      (h : ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others
        code) : Served p lib post v := by
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, t15, regs, same⟩ := freeCopyNext (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.state.work) stack frame v15 (h.state.cells _ last)
    simp only [test] at pcT
    exact .code path (next t ⟨pcT, tlsT, path.direction.trans df,
      (regs 4 (by decide)).trans top, (regs 5 (by decide)).trans frame,
      (regs 12 (by decide)).trans r12, (regs 13 (by decide)).trans r13,
      (regs 3 (by decide)).trans r3⟩ ((regs 14 (by decide)).trans v14) t15 (same.symm ▸ h))
  have read := h.header fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest_⟩ := freeCopyRow (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.state.work) stack top r15 read at_.first at_.stop
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases null : row.ptr = 0
  · simp only [null, ↓reduceIte] at rest_
    obtain ⟨pcT, tlsT, regs, same⟩ := rest_
    exact step t ⟨pcT, tlsT, dfT, (regs 4 (by decide)).trans top,
      (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans r12,
      (regs 13 (by decide)).trans r13, (regs 3 (by decide)).trans r3⟩
      ((regs 14 (by decide)).trans r14) ((regs 15 (by decide)).trans r15)
      (same.symm ▸ h.skip fixed null)
  · simp only [null, ↓reduceIte] at rest_
    obtain ⟨call, block, count⟩ := rest_
    refine h.freeRow fixed above call dfT (by decide) null block
      (count.trans (blockSize _ _)) fun v site h => ?_
    obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := site
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := kept
    exact step v ⟨pcV, tlsV, dfV, topV, k5.trans frame, k12.trans r12, k13.trans r13,
      k3.trans r3⟩ (k14.trans r14) (k15.trans r15) h

/-- The loop releases all elements of the copy. -/
private theorem closeCopyRows (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one cur rest two others code)
    (some : rest ≠ []) (above : Above vals)
    (last : (88#64, 8, cur + word (24 * rest.length)) ∈ vals)
    (site : CloseSite fs R value out stop (verifyEntry + 672) u) (r14 : u.regs 14 = one.1)
    (r15 : u.regs 15 = cur)
    (next : ∀ v end_, CloseSite fs R value out stop (verifyEntry + 705) v → v.regs 14 = one.1 →
      ReleaseState H S base start R mine k v.mem vals one end_ [] two others code →
      Served p lib post v) : Served p lib post u := by
  induction rest generalizing cur u with
  | nil => exact absurd rfl some
  | cons row rest hyp =>
    refine closeCopyRow fixed h above last site r14 r15 fun v site v14 v15 h => ?_
    by_cases none : rest = []
    · subst none
      exact next v _ site v14 h
    · simp only [none, ↓reduceIte] at site
      refine hyp h none ?_ site v14 v15
      rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add]
      rwa [List.length_cons, Nat.mul_add_one, Nat.add_comm] at last

/-- The copy is released. The variable at 88 is used by the loop. -/
theorem closeCopy (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one one.1 rest two others code)
    (above : Above vals) (gap : ∀ z ∈ cellSlots vals, SlotsApart (88#64, 8) z)
    (last : (56#64, 8, one.1 + word (24 * rest.length)) ∈ vals)
    (size : (80#64, 8, word one.2) ∈ vals)
    (site : CloseSite fs R value out stop (verifyEntry + 645) u) (r14 : u.regs 14 = one.1)
    (next : ∀ v, CloseSite fs R value out stop (verifyEntry + 750) v →
      ReleaseState H S base start R mine k v.mem vals two two.1 others (0, 0) [] code →
      Served p lib post v) : Served p lib post u := by
  have stack := fixed.frame.room fixed.ses (by decide)
  -- after the elements the outer block follows
  have finish (news : List (Word × Nat × Word)) (end_ : Word) (v : State)
      (sub : ∀ z ∈ vals, z ∈ news) (above' : Above news)
      (site : CloseSite fs R value out stop (verifyEntry + 705) v) (v14 : v.regs 14 = one.1)
      (h : ReleaseState H S base start R mine k v.mem news one end_ [] two others code) :
      Served p lib post v := by
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, rest_⟩ := freeCopyOuter (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.state.work) stack top frame v14
      (h.state.cells _ (sub _ size))
    have dfT := path.direction.trans df
    refine .code path ?_
    have less {heap : Memory} (h : ReleaseState H S base start R mine k heap news two two.1
        others (0, 0) [] code) : ReleaseState H S base start R mine k heap vals two two.1
        others (0, 0) [] code :=
      { h with state := { h.state with cells := fun z mem => h.state.cells z (sub z mem) } }
    by_cases null : one.1 = 0
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, tlsT, regs, same⟩ := rest_
      exact next t ⟨pcT, tlsT, dfT, (regs 4).trans top, (regs 5).trans frame, (regs 12).trans r12,
        (regs 13).trans r13, (regs 3).trans r3⟩ (same.symm ▸ less (h.skipOuter fixed null))
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨call, block, count⟩ := rest_
      refine h.freeOuter fixed above' call dfT (by decide) null block count fun w site h => ?_
      obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
      obtain ⟨pcE, topW, kept, tlsW, dfW⟩ := site
      dsimp only at *
      subst pcE tlsW
      rw [calleeSaved_all] at kept
      obtain ⟨k3, k5, k12, k13, -, -⟩ := kept
      obtain ⟨-, x, path', pcX, tlsX, regs, same⟩ := freeCopyDone (r := rW) (f := fW) (fs := fsW)
        (fixed.linked.work fixed.ses h.state.work)
      exact .code path' (next x ⟨pcX, tlsX, path'.direction.trans dfW, (regs 4).trans topW,
        (regs 5).trans (k5.trans frame), (regs 12).trans (k12.trans r12),
        (regs 13).trans (k13.trans r13), (regs 3).trans (k3.trans r3)⟩ (same.symm ▸ less h))
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, t15, regs, same⟩ := freeCopyStart (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.state.work) stack frame (h.state.cells _ last) r14
  have dfT := path.direction.trans df
  refine .code path ?_
  have room := h.room
  have small := h.small
  have test : (one.1 + word (24 * rest.length) = one.1) ↔ rest = [] := by
    rw [← List.length_eq_zero_iff]
    constructor
    · intro eq
      by_contra none
      have := Counts.differ one.1 (n := 24 * rest.length) (by omega) (by omega)
      simp [eq] at this
    · intro none
      simp [none, word]
  by_cases none : rest = []
  · rw [ite_eq_left (test.mpr none)] at pcT same
    subst none
    exact finish vals _ t (fun _ mem => mem) above ⟨pcT, tlsT, dfT,
      (regs 4 (by decide) (by decide)).trans top, (regs 5 (by decide) (by decide)).trans frame,
      (regs 12 (by decide) (by decide)).trans r12, (regs 13 (by decide) (by decide)).trans r13,
      (regs 3 (by decide) (by decide)).trans r3⟩ ((regs 14 (by decide) (by decide)).trans r14)
      (same.symm ▸ h)
  · simp only [test, none, ↓reduceIte] at pcT same
    obtain ⟨h1, above1⟩ := h.spill fixed above gap (one.1 + word (24 * rest.length))
    exact closeCopyRows fixed (same.symm ▸ h1) none above1 List.mem_cons_self ⟨pcT, tlsT, dfT,
      (regs 4 (by decide) (by decide)).trans top, (regs 5 (by decide) (by decide)).trans frame,
      (regs 12 (by decide) (by decide)).trans r12, (regs 13 (by decide) (by decide)).trans r13,
      (regs 3 (by decide) (by decide)).trans r3⟩ ((regs 14 (by decide) (by decide)).trans r14) t15
      fun v end_ site v14 h => finish _ end_ v (fun _ mem => List.mem_cons_of_mem _ mem) above1
        site v14 h

end BtcLean.Impl.ISA.X86.ScriptHash
