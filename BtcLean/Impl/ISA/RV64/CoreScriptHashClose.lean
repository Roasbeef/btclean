import BtcLean.Impl.ISA.RV64.CoreScriptHashFreeCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashFreeRow

/-!
  # The release loops of VerifyScript on RV64

  Checked claims:
  * All elements of the copy and its outer block are released.
  * Then the same happens to the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreSpend hiding Linked

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cur code value stop : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k : Nat} {rest others : List StackRow}
  {row : StackRow} {one two : Word × Nat} {vals : List (Word × Nat × Word)}
  {u : State} {post : State → Prop}

/-- The difference of the two bounds of a block. -/
theorem blockSize (a : Word) (n : Nat) : a + word n - a = word n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- The first header can be read. -/
theorem ReleaseState.header
    (h : ReleaseState H S base start R mine k m vals one cur (row :: rest) two others code)
    (fixed : VerifyFixed p H lib S base start R) : Span p.readable cur 24 := by
  have room := h.room
  rw [List.length_cons] at room
  refine fixed.ses.readable h.state.work (r := (cur, 24)) ⟨one, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_))),
    (Part.head (by rw [List.length_cons]; omega)).trans h.inside⟩
  rw [blocks_some (by omega)]
  exact List.mem_singleton_self _

/-- The end is reached exactly after the last element. -/
theorem lastElement (n : Nat) (small : n < 2 ^ 24) :
    (cur + word (24 * (n + 1)) = cur + 24#64) ↔ n = 0 := by
  rw [BitVec.add_right_inj, show (24#64 : Word) = word 24 from rfl, ← BitVec.toNat_inj,
    X86.Counts.value (by omega), X86.Counts.value (by omega)]
  omega

/-- The next header is aligned as well. -/
private theorem evenNext (even : cur.toNat % 8 = 0) : (cur + 24#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  change (cur.toNat + 24) % 2 ^ 64 % 8 = 0
  omega

/-- The end of an array from its next element. -/
private theorem endNext (last : stop = cur + word (24 * (row :: rest).length)) :
    stop = cur + 24#64 + word (24 * rest.length) := by
  rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, X86.Counts.add]
  rwa [List.length_cons, Nat.mul_add_one, Nat.add_comm] at last

/-- All callees keep the registers of the release. -/
private theorem closedOwn : ∀ z ∈ R.closed value, z.1 ∈ CoreSha.saved ∨ z = (2, R.sp) := by
  simp [VerifyCall.closed, VerifyCall.live, CoreSha.saved]

/-- They also keep the registers of the first loop. -/
private theorem copyLoopOwn {a b n : Word} : ∀ z ∈ R.copyLoop value a b n cur,
    z.1 ∈ CoreSha.saved ∨ z = (2, R.sp) := by
  simp [VerifyCall.copyLoop, VerifyCall.closed, VerifyCall.live, CoreSha.saved]

/-- And those of the second loop. -/
private theorem stackLoopOwn : ∀ z ∈ R.stackLoop value cur stop,
    z.1 ∈ CoreSha.saved ∨ z = (2, R.sp) := by
  simp [VerifyCall.stackLoop, VerifyCall.closed, VerifyCall.live, CoreSha.saved]

/-- The loop releases all elements of the copy. -/
private theorem closeCopyRows (fixed : VerifyFixed p H lib S base start R) {n : Word}
    (h : ReleaseState H S base start R mine k u.mem vals one cur rest two others code)
    (some : rest ≠ []) (above : Above vals) (even : cur.toNat % 8 = 0)
    (last : stop = cur + word (24 * rest.length))
    (site : VerifySite (R.copyLoop value one.1 stop n cur) (verifyEntry + 386) u)
    (next : ∀ v end_, VerifySite (R.copyLoop value one.1 stop n end_) (verifyEntry + 408) v →
      ReleaseState H S base start R mine k v.mem vals one end_ [] two others code →
      Served p lib post v) : Served p lib post u := by
  induction rest generalizing cur u with
  | nil => exact absurd rfl some
  | cons row rest hyp =>
    have room := h.room
    have small := h.small
    rw [List.length_cons] at room
    have test : (stop = cur + 24#64) ↔ rest = [] := by
      rw [last, List.length_cons]
      exact (lastElement rest.length (by omega)).trans List.length_eq_zero_iff
    have at_ := h.here 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero, Nat.mul_zero, word, BitVec.add_zero] at at_
    -- after the element the pointer moves on
    have step (v : State)
        (site : VerifySite (R.copyLoop value one.1 stop n cur) (verifyEntry + 402) v)
        (h : ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others
          code) : Served p lib post v := by
      obtain ⟨pc, r, m⟩ := v
      obtain ⟨pcE, hold⟩ := site
      dsimp only at *
      subst pcE
      obtain ⟨t, path, pcT, regs, same⟩ := freeCopyNext
        (fixed.linked.work fixed.ses h.state.work) hold
      simp only [test] at pcT
      refine .code path ?_
      by_cases none : rest = []
      · subst none
        exact next t _ ⟨pcT, regs⟩ (same.symm ▸ h)
      · simp only [none, ↓reduceIte] at pcT
        exact hyp (same.symm ▸ h) none (evenNext even) (endNext last) ⟨pcT, regs⟩
    have read := h.header fixed
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, regs, same, rest_⟩ := freeCopyRow
      (fixed.linked.work fixed.ses h.state.work) hold read even at_.first at_.stop
    refine .code path ?_
    by_cases null : row.ptr = 0
    · simp only [null, ↓reduceIte] at rest_
      exact step t ⟨rest_, regs⟩ (same.symm ▸ h.skip fixed null)
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, link, block, count⟩ := rest_
      exact (same.symm ▸ h :).freeRow fixed above
        ⟨pcT, rfl, link, (copyLoopRegs regs).1, fun _ _ => rfl⟩ (by decide) null block
        (count.trans (blockSize _ _)) fun v site h =>
          step v ⟨site.pc, backRegs regs site copyLoopOwn⟩ h

/-- The copy is released. -/
theorem closeCopy (fixed : VerifyFixed p H lib S base start R)
    (h : ReleaseState H S base start R mine k u.mem vals one one.1 rest two others code)
    (above : Above vals) (even : one.1.toNat % 8 = 0)
    (site : VerifySite (R.leaving one.1 (one.1 + word (24 * rest.length)) (one.1 + word one.2)
      value) (verifyEntry + 380) u)
    (next : ∀ v, VerifySite (R.closed value) (verifyEntry + 424) v →
      ReleaseState H S base start R mine k v.mem vals two two.1 others (0, 0) [] code →
      Served p lib post v) : Served p lib post u := by
  -- after the elements the outer block follows
  have finish (v : State) (end_ : Word)
      (site : VerifySite (R.copyLoop value one.1 (one.1 + word (24 * rest.length))
        (one.1 + word one.2 - one.1) end_) (verifyEntry + 408) v)
      (h : ReleaseState H S base start R mine k v.mem vals one end_ [] two others code) :
      Served p lib post v := by
    obtain ⟨pc, r, m⟩ := v
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, regs, same, rest_⟩ := freeCopyOuter
      (fixed.linked.work fixed.ses h.state.work) hold
    refine .code path ?_
    by_cases null : one.1 = 0
    · simp only [null, ↓reduceIte] at rest_
      exact next t ⟨rest_, regs⟩ (same.symm ▸ h.skipOuter fixed null)
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, link, block, count⟩ := rest_
      exact (same.symm ▸ h :).freeOuter fixed above
        ⟨pcT, rfl, link, (closedRegs regs).1, fun _ _ => rfl⟩ (by decide) null block
        (count.trans (blockSize _ _)) fun v site h =>
          next v ⟨site.pc, backRegs regs site closedOwn⟩ h
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, regs, same⟩ := freeCopyStart
    (fixed.linked.work fixed.ses h.state.work) hold
  refine .code path ?_
  have room := h.room
  have small := h.small
  have test : (one.1 + word (24 * rest.length) = one.1) ↔ rest = [] := by
    rw [← List.length_eq_zero_iff]
    constructor
    · intro eq
      by_contra none
      have := X86.Counts.differ one.1 (n := 24 * rest.length) (by omega) (by omega)
      simp [eq] at this
    · intro none
      simp [none, word]
  by_cases none : rest = []
  · rw [ite_eq_left (test.mpr none)] at pcT
    subst none
    exact finish t _ ⟨pcT, regs⟩ (same.symm ▸ h)
  · simp only [test, none, ↓reduceIte] at pcT
    exact closeCopyRows fixed (same.symm ▸ h) none above even rfl ⟨pcT, regs⟩ finish

/-- The loop releases all elements of the stack. -/
private theorem closeRows (fixed : VerifyFixed p H lib S base start R)
    (h : ReleaseState H S base start R mine k u.mem vals one cur rest two others code)
    (some : rest ≠ []) (above : Above vals) (even : cur.toNat % 8 = 0)
    (first : (56#64, 8, one.1) ∈ vals)
    (last : stop = cur + word (24 * rest.length))
    (site : VerifySite (R.stackLoop value cur stop) (verifyEntry + 432) u)
    (next : ∀ v end_, VerifySite (R.stackLoop value end_ one.1) (verifyEntry + 456) v →
      ReleaseState H S base start R mine k v.mem vals one end_ [] two others code →
      Served p lib post v) : Served p lib post u := by
  induction rest generalizing cur u with
  | nil => exact absurd rfl some
  | cons row rest hyp =>
    have room := h.room
    have small := h.small
    rw [List.length_cons] at room
    have test : (stop = cur + 24#64) ↔ rest = [] := by
      rw [last, List.length_cons]
      exact (lastElement rest.length (by omega)).trans List.length_eq_zero_iff
    have stack := fixed.frame.room fixed.ses
    have at_ := h.here 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero, Nat.mul_zero, word, BitVec.add_zero] at at_
    -- after the element the pointer moves on
    have step (v : State) (site : VerifySite (R.stackLoop value cur stop) (verifyEntry + 448) v)
        (h : ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others
          code) : Served p lib post v := by
      obtain ⟨pc, r, m⟩ := v
      obtain ⟨pcE, hold⟩ := site
      dsimp only at *
      subst pcE
      obtain ⟨t, path, same, rest_⟩ := freeNext (fixed.linked.work fixed.ses h.state.work) stack
        hold (h.state.cells _ first)
      refine .code path ?_
      by_cases none : rest = []
      · rw [ite_eq_left (test.mpr none)] at rest_
        subst none
        rw [test.mpr rfl] at rest_
        exact next t _ ⟨rest_.1, rest_.2⟩ (same.symm ▸ h)
      · rw [ite_eq_right (mt test.mp none)] at rest_
        exact hyp (same.symm ▸ h) none (evenNext even) (endNext last) ⟨rest_.1, rest_.2⟩
    have read := h.header fixed
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, regs, same, rest_⟩ := freeRow
      (fixed.linked.work fixed.ses h.state.work) hold read even at_.first at_.stop
    refine .code path ?_
    by_cases null : row.ptr = 0
    · simp only [null, ↓reduceIte] at rest_
      exact step t ⟨rest_, regs⟩ (same.symm ▸ h.skip fixed null)
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, link, block, count⟩ := rest_
      exact (same.symm ▸ h :).freeRow fixed above
        ⟨pcT, rfl, link, (stackLoopRegs regs).1, fun _ _ => rfl⟩ (by decide) null block
        (count.trans (blockSize _ _)) fun v site h =>
          step v ⟨site.pc, backRegs regs site stackLoopOwn⟩ h

/-- The stack is released. -/
theorem closeStack (fixed : VerifyFixed p H lib S base start R)
    (h : ReleaseState H S base start R mine k u.mem vals one one.1 rest (0, 0) [] code)
    (above : Above vals) (even : one.1.toNat % 8 = 0) (first : (56#64, 8, one.1) ∈ vals)
    (last : (64#64, 8, one.1 + word (24 * rest.length)) ∈ vals)
    (size : (72#64, 8, one.1 + word one.2) ∈ vals)
    (site : VerifySite (R.closed value) (verifyEntry + 424) u)
    (next : ∀ v, VerifySite (R.closed value) (verifyEntry + 472) v →
      ReleaseState H S base start R mine k v.mem vals (0, 0) 0 [] (0, 0) [] code →
      Served p lib post v) : Served p lib post u := by
  have stack := fixed.frame.room fixed.ses
  -- after the elements the outer block follows
  have finish (v : State) (end_ : Word)
      (site : VerifySite (R.stackLoop value end_ one.1) (verifyEntry + 456) v)
      (h : ReleaseState H S base start R mine k v.mem vals one end_ [] (0, 0) [] code) :
      Served p lib post v := by
    obtain ⟨pc, r, m⟩ := v
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, regs, same, rest_⟩ := freeOuter
      (fixed.linked.work fixed.ses h.state.work) stack hold (h.state.cells _ size)
    refine .code path ?_
    by_cases null : one.1 = 0
    · simp only [null, ↓reduceIte] at rest_
      exact next t ⟨rest_, regs⟩ (same.symm ▸ h.skipOuter fixed null)
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, link, block, count⟩ := rest_
      exact (same.symm ▸ h :).freeOuter fixed above
        ⟨pcT, rfl, link, (closedRegs regs).1, fun _ _ => rfl⟩ (by decide) null block
        (count.trans (blockSize _ _)) fun v site h =>
          next v ⟨site.pc, backRegs regs site closedOwn⟩ h
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, regs, same⟩ := freeStart (fixed.linked.work fixed.ses h.state.work) stack
    hold (h.state.cells _ first) (h.state.cells _ last)
  refine .code path ?_
  have room := h.room
  have small := h.small
  have test : (one.1 = one.1 + word (24 * rest.length)) ↔ rest = [] := by
    rw [eq_comm, ← List.length_eq_zero_iff]
    constructor
    · intro eq
      by_contra none
      have := X86.Counts.differ one.1 (n := 24 * rest.length) (by omega) (by omega)
      simp [eq] at this
    · intro none
      simp [none, word]
  by_cases none : rest = []
  · rw [ite_eq_left (test.mpr none)] at pcT
    subst none
    rw [← test.mpr rfl] at regs
    exact finish t _ ⟨pcT, regs⟩ (same.symm ▸ h)
  · simp only [test, none, ↓reduceIte] at pcT
    exact closeRows fixed (same.symm ▸ h) none above even first rfl ⟨pcT, regs⟩ finish

end BtcLean.Impl.ISA.RV64.CoreScriptHash
