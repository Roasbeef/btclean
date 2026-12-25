import BtcLean.Impl.ISA.X86.ScriptHashClose

/-!
  # The release of the stack at the end of VerifyScript on x86-64

  Checked claims:
  * All elements of the stack and its outer block are released.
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

/-- One turn of the loop over the stack. -/
private theorem closeRow (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one cur (row :: rest) two others code)
    (above : Above vals) (gap : ∀ z ∈ cellSlots vals, SlotsApart (88#64, 8) z)
    (last : stop = cur + word (24 * (rest.length + 1)))
    (site : CloseSite fs R value out stop (verifyEntry + 768) u) (r14 : u.regs 14 = cur)
    (next : ∀ v, CloseSite fs R value out stop
      (if rest = [] then verifyEntry + 813 else verifyEntry + 768) v →
      v.regs 14 = cur + 24#64 →
      ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others code →
      Served p lib post v) : Served p lib post u := by
  have room := h.room
  have small := h.small
  rw [List.length_cons] at room
  have test : (cur + 24#64 = stop) ↔ rest = [] := by
    rw [last, eq_comm]
    exact (lastElement rest.length (by omega)).trans List.length_eq_zero_iff
  have stack := fixed.frame.room fixed.ses (by decide)
  have at_ := h.here 0 (Nat.zero_lt_succ _)
  simp only [List.getElem_cons_zero, Nat.mul_zero, word, BitVec.add_zero] at at_
  -- after the element the pointer moves on
  have step (v : State) (site : CloseSite fs R value out stop (verifyEntry + 798) v)
      (v14 : v.regs 14 = cur)
      (h : ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others
        code) : Served p lib post v := by
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, t14, regs, same⟩ := freeNext (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.state.work) v14 r3
    simp only [test] at pcT
    exact .code path (next t ⟨pcT, tlsT, path.direction.trans df,
      (regs 4 (by decide) (by decide)).trans top, (regs 5 (by decide) (by decide)).trans frame,
      (regs 12 (by decide) (by decide)).trans r12, (regs 13 (by decide) (by decide)).trans r13,
      (regs 3 (by decide) (by decide)).trans r3⟩ t14 (same.symm ▸ h))
  have read := h.header fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest_⟩ := freeRow (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.state.work) stack top frame r14 read at_.first at_.stop
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases null : row.ptr = 0
  · simp only [null, ↓reduceIte] at rest_
    obtain ⟨pcT, tlsT, regs, same⟩ := rest_
    exact step t ⟨pcT, tlsT, dfT, (regs 4 (by decide)).trans top,
      (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans r12,
      (regs 13 (by decide)).trans r13, (regs 3 (by decide)).trans r3⟩
      ((regs 14 (by decide)).trans r14) (same.symm ▸ h.skip fixed null)
  · simp only [null, ↓reduceIte] at rest_
    obtain ⟨call, block, count⟩ := rest_
    obtain ⟨h1, above1⟩ := h.spill fixed above gap (row.ptr + BitVec.ofNat 64 row.cap)
    refine h1.freeRow fixed above1 call dfT (by decide) null block
      (count.trans (blockSize _ _)) fun v site h2 => ?_
    obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := site
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, k13, k14, -⟩ := kept
    exact step v ⟨pcV, tlsV, dfV, topV, k5.trans frame, k12.trans r12, k13.trans r13,
      k3.trans r3⟩ (k14.trans r14) { h2 with state := { h2.state with
        cells := fun z mem => h2.state.cells z (List.mem_cons_of_mem _ mem) } }

/-- The loop releases all elements of the stack. -/
private theorem closeRows (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one cur rest two others code)
    (some : rest ≠ []) (above : Above vals)
    (gap : ∀ z ∈ cellSlots vals, SlotsApart (88#64, 8) z)
    (last : stop = cur + word (24 * rest.length))
    (site : CloseSite fs R value out stop (verifyEntry + 768) u) (r14 : u.regs 14 = cur)
    (next : ∀ v end_, CloseSite fs R value out stop (verifyEntry + 813) v →
      ReleaseState H S base start R mine k v.mem vals one end_ [] two others code →
      Served p lib post v) : Served p lib post u := by
  induction rest generalizing cur u with
  | nil => exact absurd rfl some
  | cons row rest hyp =>
    refine closeRow fixed h above gap last site r14 fun v site v14 h => ?_
    by_cases none : rest = []
    · subst none
      exact next v _ site h
    · simp only [none, ↓reduceIte] at site
      refine hyp h none ?_ site v14
      rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add]
      rwa [List.length_cons, Nat.mul_add_one, Nat.add_comm] at last

/-- The stack is released. -/
theorem closeStack (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals one one.1 rest (0, 0) [] code)
    (above : Above vals) (gap : ∀ z ∈ cellSlots vals, SlotsApart (88#64, 8) z)
    (last : stop = one.1 + word (24 * rest.length))
    (size : (128#64, 8, one.1 + word one.2) ∈ vals)
    (site : CloseSite fs R value one.1 stop (verifyEntry + 750) u)
    (next : ∀ v, CloseSite fs R value one.1 stop (verifyEntry + 836) v →
      ReleaseState H S base start R mine k v.mem vals (0, 0) 0 [] (0, 0) [] code →
      Served p lib post v) : Served p lib post u := by
  have stack := fixed.frame.room fixed.ses (by decide)
  -- after the elements the outer block follows
  have finish (end_ : Word) (v : State)
      (site : CloseSite fs R value one.1 stop (verifyEntry + 813) v)
      (h : ReleaseState H S base start R mine k v.mem vals one end_ [] (0, 0) [] code) :
      Served p lib post v := by
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, rest_⟩ := freeOuter (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.state.work) stack top frame r13 (h.state.cells _ size)
    have dfT := path.direction.trans df
    refine .code path ?_
    by_cases null : one.1 = 0
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨pcT, tlsT, regs, same⟩ := rest_
      exact next t ⟨pcT, tlsT, dfT, (regs 4).trans top, (regs 5).trans frame, (regs 12).trans r12,
        (regs 13).trans r13, (regs 3).trans r3⟩ (same.symm ▸ h.skipOuter fixed null)
    · simp only [null, ↓reduceIte] at rest_
      obtain ⟨call, block, count⟩ := rest_
      refine h.freeOuter fixed above call dfT (by decide) null block
        (count.trans (blockSize _ _)) fun w site h => ?_
      obtain ⟨pcW, topW, kept, tlsW, dfW⟩ := site
      rw [calleeSaved_all] at kept
      obtain ⟨k3, k5, k12, k13, -, -⟩ := kept
      exact next w ⟨pcW, tlsW, dfW, topW, k5.trans frame, k12.trans r12, k13.trans r13,
        k3.trans r3⟩ h
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, t14, regs, same⟩ := freeStart (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.state.work) r13 r3
  have dfT := path.direction.trans df
  refine .code path ?_
  have room := h.room
  have small := h.small
  have test : (one.1 = stop) ↔ rest = [] := by
    rw [last, eq_comm, ← List.length_eq_zero_iff]
    constructor
    · intro eq
      by_contra none
      have := Counts.differ one.1 (n := 24 * rest.length) (by omega) (by omega)
      simp [eq] at this
    · intro none
      simp [none, word]
  have site' (pc : Word) (eq : t.pc = pc) : CloseSite fsU R value one.1 stop pc t :=
    ⟨eq, tlsT, dfT, (regs 4 (by decide)).trans top, (regs 5 (by decide)).trans frame,
      (regs 12 (by decide)).trans r12, (regs 13 (by decide)).trans r13,
      (regs 3 (by decide)).trans r3⟩
  by_cases none : rest = []
  · rw [ite_eq_left (test.mpr none)] at pcT
    subst none
    exact finish _ t (site' _ pcT) (same.symm ▸ h)
  · simp only [test, none, ↓reduceIte] at pcT
    exact closeRows fixed (same.symm ▸ h) none above gap last (site' _ pcT) t14
      fun v end_ site h => finish end_ v site h

end BtcLean.Impl.ISA.X86.ScriptHash
