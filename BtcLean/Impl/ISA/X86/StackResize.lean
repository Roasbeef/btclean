import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigVectorStorage
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.SessionPart
import BtcLean.Impl.ISA.X86.StackResizeCode

/-!
  # The stack without its last element on x86-64

  Checked claims:
  * A call that asks for one element less releases the block of the last
    element and stores the new end.
  * It changes nothing else outside its own frame.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp vec out guard back : Word} {g : Nat → Word} {row : StackRow}
  {mine : List (Word × Nat)} {n k : Nat} {u : State} {post : State → Prop}

/-- A call for the first `n` of `n + 1` elements. The last one is `row`. -/
structure ResizeEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs sp vec out back : Word) (g : Nat → Word) (n : Nat) (row : StackRow)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = resizeEntry
  /-- The stack pointer. -/
  top : u.regs 4 = sp + 88#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = g j
  /-- The return address. -/
  link : readLE u.mem (sp + 88#64) 8 = back
  /-- The caller is a user program. -/
  user : back.toNat < 2 ^ 47
  /-- The first argument is the stack. -/
  stackArg : u.regs 7 = vec
  /-- The second argument is the new size. -/
  sizeArg : u.regs 6 = word n
  /-- The stack is small. -/
  small : n < 2 ^ 31
  /-- The start of the headers. -/
  first : readLE u.mem vec 8 = out
  /-- Their end. -/
  last : readLE u.mem (vec + 8#64) 8 = out + word (24 * (n + 1))
  /-- The last element. -/
  elem : row.At u.mem (out + word (24 * n))
  /-- Its header can be read. -/
  read : UserSpan p.readable (out + word (24 * n)) 24
  /-- It is not in the frame. -/
  away : Apart (sp - BitVec.ofNat 64 4104, 4104 + 96) (out + word (24 * n), 24)
  /-- The storage. -/
  work : HeapWork H S base u.mem (row.blocks ++ mine) k

/-- What the function may change. -/
def resizeRanges (sp vec : Word) (row : StackRow) : List (Word × Nat) :=
  (sp - BitVec.ofNat 64 4104, 4104 + 96) :: (vec + 8#64, 8) :: row.blocks

/-- The slots of the saved registers. -/
private theorem savedFit : ∀ o ∈ cellSlots (resizeSaved guard back g),
    (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤ 4104 + 96 := by
  simp only [resizeSaved, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The last element is released and the stack is shorter. -/
theorem resizeLast (ses : Session p H lib S base fs) (frame : StackFrame S 4104 96 sp)
    (linked : Linked p base) (canary : readLE base (fs + 40#64) 8 = guard)
    (inside : Part (vec, 16) S)
    (apart : Apart (sp - BitVec.ofNat 64 4104, 4104 + 96) (vec, 16))
    (entry : ResizeEntry p H S base fs sp vec out back g n row mine k u)
    (next : ∀ v, CallSite (sp + 96#64) fs g back v → HeapWork H S base v.mem mine k →
      HeapTrail H (resizeRanges sp vec row) u.mem v.mem [] →
      readLE v.mem (vec + 8#64) 8 = out + word (24 * n) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have guard' := (ses.canary entry.work).trans canary
  have saved := calleeSaved_all.mp entry.saved
  have code := linked.work ses entry.work
  have endInside : Part (vec + 8#64, 8) S := .trans (.at_ (s := (vec, 16)) 8#64 8 (by simp)) inside
  have endApart : Apart (sp - BitVec.ofNat 64 4104, 4104 + 96) (vec + 8#64, 8) :=
    apart.mono_right (.at_ (s := (vec, 16)) 8#64 8 (by simp))
  have scratch : Part (callRange sp) (sp - BitVec.ofNat 64 4104, 4104 + 96) := by
    have := (StackFrame.whole frame).slot 18446744073709547512#64 4096 (by decide)
    exact this
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pc, top, tls, df, -, link, user, obj, count, small, first, last, elem, read, away,
    work⟩ := entry
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, t4, t5, t12, t13, t3, keep, cells⟩ := resizeEnter (f := f)
    (fs := fsU) code room top obj count small ses.tls (frame.guard ses) guard' link
    (span_part ses.read inside (by norm_num)) apart.reads first last
  have same : resizeSaved guard back r = resizeSaved guard back g := by
    obtain ⟨s3, s5, s12, s13, s14, s15⟩ := saved
    simp only [resizeSaved, s3, s5, s12, s13, s14, s15]
  rw [same] at cells
  have fits : ∀ o ∈ [((0#64 : Word), 88)], (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤
      4104 + 96 := by decide
  have whole : ∀ r ∈ spots sp [((0#64 : Word), 88)],
      Part r (sp - BitVec.ofNat 64 4104, 4104 + 96) := (StackFrame.whole frame).slots fits
  have work1 := frame.changes work keep fits
  have trail1 : HeapTrail H (resizeRanges sp vec row) m t.mem [] :=
    HeapTrail.start.changes keep (frame.owned work fits) fun q mem =>
      ⟨_, List.mem_append_left _ List.mem_cons_self, whole q mem⟩
  have gap : Clear (spots sp [((0#64 : Word), 88)]) (out + word (24 * n)) 24 :=
    Clear.apart (r := (out + word (24 * n), 24)) fun q mem => away.mono (whole q mem)
  have firstT : readLE t.mem (out + word (24 * n)) 8 = row.ptr :=
    (keep.read (by simpa using gap.field 0 8 (by decide))).trans elem.first
  have stopT : readLE t.mem (out + word (24 * n) + 16#64) 8 = row.ptr + word row.cap :=
    (keep.read (gap.field 16 8 (by decide))).trans elem.stop
  have code1 := linked.work ses work1
  have dfT := path.direction.trans df
  refine .code path ?_
  -- The end of the function, from any memory in which the block is gone.
  have finish (v : State) (pcV : v.pc = resizeEntry + 165) (tlsV : v.fsBase = fsU)
      (dfV : v.directionFlag = false) (v4 : v.regs 4 = sp) (v5 : v.regs 5 = out + word (24 * n))
      (v3 : v.regs 3 = out + word (24 * n) + 24#64) (v12 : v.regs 12 = vec)
      (v13 : v.regs 13 = out + word (24 * n)) (cells : Cells v.mem sp (resizeSaved guard back g))
      (work : HeapWork H S base v.mem mine k)
      (trail : HeapTrail H (resizeRanges sp vec row) m v.mem []) : Served p lib post v := by
    obtain ⟨pcX, r1, f1, m1, fs1⟩ := v
    dsimp only at *
    subst pcV tlsV
    obtain ⟨-, w, path2, pcW, tlsW, w4, memW⟩ := resizeStore (f := f1) (fs := fs1)
      (linked.work ses work) v5 v3 v12 v13 (span_part ses.write endInside (by norm_num))
    have own : ∀ q ∈ [((vec + 8#64, 8) : Word × Nat)], ∃ s ∈ S :: mine, Part q s :=
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, endInside⟩
    have keepW : Changes [(vec + 8#64, 8)] m1 w.mem := memW ▸ storeLE_changes
    have workW := work.changes keepW own
    have trailW := trail.changes keepW (fun q mem => work.owned (own q mem))
      (List.forall_mem_singleton.mpr ⟨(vec + 8#64, 8), by simp [resizeRanges], .refl⟩)
    have cellsW := cells.changes keepW (List.forall_mem_singleton.mpr fun q mem =>
      (endApart.mono ((StackFrame.whole frame).slots savedFit q mem)).symm)
    have guardW := (ses.canary workW).trans canary
    have dfW := path2.direction.trans dfV
    obtain ⟨pcX, r2, f2, m2, fs2⟩ := w
    dsimp only at *
    subst pcW tlsW
    obtain ⟨-, x, path3, pcX, tlsX, x4, savedX, memX⟩ := resizeLeave (f := f2)
      (linked.work ses workW) room (w4.trans v4) ses.tls guardW cellsW user
    refine .code (path2.trans path3) (next x ⟨pcX, x4, savedX, tlsX,
      path3.direction.trans dfW⟩ (memX.symm ▸ workW) (memX.symm ▸ trailW) ?_)
    rw [memX, memW]
    exact StackReads.eight ..
  obtain ⟨pcX, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT
  obtain ⟨-, v, path2, rest⟩ := resizeTest (f := f') (fs := fs') code1 room t4 t5 read firstT stopT
    elem.null
  have dfV := path2.direction.trans dfT
  refine .code path2 ?_
  by_cases none : row.cap = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcV, tlsV, regs, memV⟩ := rest
    have empty : row.blocks = [] := by simp [StackRow.blocks, scriptBlocks, none]
    rw [empty, List.nil_append] at work1
    exact finish v pcV tlsV dfV ((regs 4 (by simp)).trans t4) ((regs 5 (by simp)).trans t5)
      ((regs 3 (by simp)).trans t3) ((regs 12 (by simp)).trans t12)
      ((regs 13 (by simp)).trans t13) (memV.symm ▸ cells) (memV.symm ▸ work1)
      (memV.symm ▸ trail1)
  · rw [ite_eq_right none] at rest
    obtain ⟨call, v7, v6⟩ := rest
    have one : row.blocks = [(row.ptr, row.cap)] := blocks_some none
    rw [one, List.singleton_append] at work1
    have size := elem.small
    have linkFit : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
        (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤ 4104 + 96 := by decide
    have keepC := callChanges call
    have workC := frame.changes work1 keepC linkFit
    have trailC := trail1.changes keepC (frame.owned work1 linkFit) fun q mem =>
      ⟨_, List.mem_append_left _ List.mem_cons_self, (StackFrame.whole frame).slots linkFit q mem⟩
    have cellsC := cells.changes keepC (spots_apart (by
      simp only [resizeSaved, cellSlots, List.map_cons, List.map_nil]
      decide))
    refine destroyBlock ses frame (by decide) (by decide) call dfV (by decide) workC (by omega)
      trailC ⟨_, List.mem_cons_self, scratch⟩ ⟨(row.ptr, row.cap), by simp [resizeRanges, one],
        .refl⟩ v7 v6 fun w site keepW workW trailW => ?_
    have cellsW := cellsC.keeps keepW (frame.owned workC savedFit) (by
      intro q mem z own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (workC.away _ List.mem_cons_self).mono_right (frame.slots savedFit z own)
      · refine spots_apart (os := callSlots) (zs := cellSlots (resizeSaved guard back g)) ?_ q
          (by simpa [spots, callSlots, callRange] using mem) z own
        simp only [resizeSaved, cellSlots, List.map_cons, List.map_nil]
        decide)
    obtain ⟨w3, w5, w12, w13, -, -⟩ := calleeSaved_all.mp site.kept
    exact finish w site.pc site.tls site.direction site.top (w5.trans t5) (w3.trans t3)
      (w12.trans t12) (w13.trans t13) cellsW workW trailW

end BtcLean.Impl.ISA.X86.Witness
