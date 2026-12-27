import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalWord
import BtcLean.Impl.ISA.RV64.CoreExecuteCall
import BtcLean.Impl.ISA.RV64.CoreStackResizeCode
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The stack without its last element on RV64

  Checked claims:
  * A call that asks for one element less releases the block of the last
    element and stores the new end.
  * It changes nothing else outside its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs StaticWord thirdAt third)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {sp vec out cell guard back : Word} {g : Nat → Word} {row : StackRow}
  {mine : List (Word × Nat)} {n k : Nat} {u : State} {post : State → Prop}

/-- A call for the first `n` of `n + 1` elements. The last one is `row`. -/
structure ResizeEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (sp vec out back : Word) (g : Nat → Word) (n : Nat) (row : StackRow)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = resizeEntry
  /-- The stack pointer. -/
  top : u.regs 2 = sp + 96#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ CoreSha.saved, u.regs j = g j
  /-- The return address. -/
  link : u.regs 1 = back
  /-- It is even. -/
  even : back.toNat % 2 = 0
  /-- The first argument is the stack. -/
  stackArg : u.regs 10 = vec
  /-- The second argument is the new size. -/
  sizeArg : u.regs 11 = word n
  /-- The stack is small. -/
  small : n ≤ 4000000
  /-- The start of the headers. -/
  first : readLE u.mem vec 8 = out
  /-- Their end. -/
  last : readLE u.mem (vec + 8#64) 8 = out + word (24 * (n + 1))
  /-- The last element. -/
  elem : row.At u.mem (out + word (24 * n))
  /-- Its header can be read. -/
  read : Span p.readable (out + word (24 * n)) 24
  /-- It is aligned. -/
  aligned : (out + word (24 * n)).toNat % 8 = 0
  /-- It is not in the frame. -/
  away : Apart (sp - BitVec.ofNat 64 4096, 4096 + 96) (out + word (24 * n), 24)
  /-- The storage. -/
  work : HeapWork H S base u.mem (row.blocks ++ mine) k

/-- What the function may change. -/
def resizeRanges (sp vec : Word) (row : StackRow) : List (Word × Nat) :=
  (sp - BitVec.ofNat 64 4096, 4096 + 96) :: (vec + 8#64, 8) :: row.blocks

/-- The slots of the saved registers. -/
private theorem savedFit : ∀ o ∈ cellSlots (resizeSaved guard back g),
    (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4096 + 96 := by
  simp only [resizeSaved, cellSlots, List.map_cons, List.map_nil]
  decide

/-- They lie above the stack of the storage call. -/
private theorem savedAbove : ∀ o ∈ [((18446744073709547520#64 : Word), 4096)],
    ∀ z ∈ cellSlots (resizeSaved guard back g), SlotsApart o z := by
  simp only [resizeSaved, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The registers of the body are kept by the storage call. -/
private theorem resizeOwn {last : Word} : ∀ v ∈ resizeRegs g sp vec last cell,
    v.1 ∈ CoreSha.saved ∨ v = (2, sp) := by
  simp [resizeRegs, resizeLive, CoreSha.saved]

/-- The last element is released and the stack is shorter. -/
theorem resizeLast (ses : Session p H lib S base cell) (frame : StackFrame S 4096 96 sp)
    (linked : Linked p base) (ratio : StaticWord p H S base thirdAt 8 third)
    (inside : Part (vec, 16) S) (even : vec.toNat % 8 = 0)
    (apart : Apart (sp - BitVec.ofNat 64 4096, 4096 + 96) (vec, 16))
    (entry : ResizeEntry p H S base sp vec out back g n row mine k u)
    (next : ∀ v, CallSite (sp + 96#64) g back v → HeapWork H S base v.mem mine k →
      HeapTrail H (resizeRanges sp vec row) u.mem v.mem [] →
      readLE v.mem (vec + 8#64) 8 = out + word (24 * n) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses
  have code := linked.work ses entry.work
  have seen := frame.seen ses entry.work
  have endInside : Part (vec + 8#64, 8) S := .trans (.at_ (s := (vec, 16)) 8#64 8 (by simp)) inside
  have endApart : Apart (sp - BitVec.ofNat 64 4096, 4096 + 96) (vec + 8#64, 8) :=
    apart.mono_right (.at_ (s := (vec, 16)) 8#64 8 (by simp))
  have access : Span p.readable vec 16 := (ses.stack inside).1
  have own : DataAccess p.writable (vec + 8#64) 8 :=
    field_access (k := 16) (ses.stack inside).2 even 8#64 8 (by decide) (by decide)
  have whole {os : List (Word × Nat)}
      (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4096 + 96) :
      ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4096, 4096 + 96) :=
    fun q mem => FrameShape.slots (A := ⟨4096, 96⟩) fit q mem
  have ratioU := ratio.now entry.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, top, saved, link, evenBack, obj, count, small, first, last, elem, read, aligned,
    away, work⟩ := entry
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, keep, cells⟩ := resizeEnter code room top saved link seen obj count
    small access even apart.reads first last ratioU ratio.read
    ((ratio.away.mono frame.inside).reads)
  have fits : ∀ o ∈ [((0#64 : Word), 96)], (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤
      4096 + 96 := by decide
  have work1 := frame.changes work keep fits
  have trail1 : HeapTrail H (resizeRanges sp vec row) m t.mem [] :=
    HeapTrail.start.changes keep (frame.owned work fits) fun q mem =>
      ⟨_, List.mem_append_left _ List.mem_cons_self, whole fits q mem⟩
  have gap : Clear (spots sp [((0#64 : Word), 96)]) (out + word (24 * n)) 24 :=
    Clear.apart (r := (out + word (24 * n), 24)) fun q mem => away.mono (whole fits q mem)
  have firstT : readLE t.mem (out + word (24 * n)) 8 = row.ptr :=
    (keep.read (by simpa using gap.field 0 8 (by decide))).trans elem.first
  have stopT : readLE t.mem (out + word (24 * n) + 16#64) 8 = row.ptr + word row.cap :=
    (keep.read (gap.field 16 8 (by decide))).trans elem.stop
  refine .code path ?_
  -- The end of the function, from any memory in which the block is gone.
  have finish (v : State) (pcV : v.pc = resizeEntry + 146)
      (regsV : Regs (resizeRegs g sp vec (out + word (24 * n)) cell) v.regs)
      (cells : Cells v.mem sp (resizeSaved (readLE base cell 8) back g))
      (work : HeapWork H S base v.mem mine k)
      (trail : HeapTrail H (resizeRanges sp vec row) m v.mem []) : Served p lib post v := by
    obtain ⟨pcX, r1, m1⟩ := v
    dsimp only at *
    subst pcV
    obtain ⟨w, path2, pcW, regsW, memW⟩ := resizeStore (linked.work ses work) regsV own
    have inner : ∀ q ∈ [((vec + 8#64, 8) : Word × Nat)], ∃ s ∈ S :: mine, Part q s :=
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, endInside⟩
    have keepW : Changes [(vec + 8#64, 8)] m1 w.mem := memW ▸ storeLE_changes
    have workW := work.changes keepW inner
    have trailW := trail.changes keepW (fun q mem => work.owned (inner q mem))
      (List.forall_mem_singleton.mpr ⟨(vec + 8#64, 8), by simp [resizeRanges], .refl⟩)
    have cellsW := cells.changes keepW (List.forall_mem_singleton.mpr fun q mem =>
      (endApart.mono (whole savedFit q mem)).symm)
    obtain ⟨pcX, r2, m2⟩ := w
    dsimp only at *
    subst pcW
    obtain ⟨x, path3, site, memX⟩ := resizeLeave (linked.work ses workW) room regsW
      (frame.seen ses workW) cellsW evenBack
    refine .code (path2.trans path3) (next x site (memX.symm ▸ workW) (memX.symm ▸ trailW) ?_)
    rw [memX, memW]
    exact X86.StackReads.eight ..
  obtain ⟨pcX, r', m'⟩ := t
  dsimp only at *
  subst pcT
  obtain ⟨v, path2, regsV, memV, rest⟩ := resizeTest (linked.work ses work1) regsT read
    aligned firstT stopT elem.null
  refine .code path2 ?_
  subst memV
  by_cases none : row.cap = 0
  · rw [ite_eq_left none] at rest
    have empty : row.blocks = [] := by simp [StackRow.blocks, scriptBlocks, none]
    rw [empty, List.nil_append] at work1
    exact finish v rest regsV cells work1 trail1
  · rw [ite_eq_right none] at rest
    obtain ⟨pcV, linkV, block, size⟩ := rest
    have one : row.blocks = [(row.ptr, row.cap)] := blocks_some none
    rw [one, List.singleton_append] at work1
    have limit := elem.small
    refine destroyBlock ses frame (by decide) (back := resizeEntry + 146)
      ⟨pcV, rfl, linkV, (resizeRegs_all regsV).1, fun _ _ => rfl⟩ (by decide) work1 (by omega)
      trail1 ⟨_, List.mem_cons_self, whole (os := [(18446744073709547520#64, 4096)]) (by decide) _
        (List.mem_singleton_self _)⟩ ⟨(row.ptr, row.cap), by simp [resizeRanges, one], .refl⟩
      block size fun w site keepW workW trailW => ?_
    have cellsW := cells.keeps keepW (frame.owned work1 savedFit) (by
      intro q mem z own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (work1.away _ List.mem_cons_self).mono_right (frame.slots savedFit z own)
      · exact spots_apart savedAbove q mem z own)
    exact finish w site.pc (returnRegs regsV site resizeOwn) cellsW workW trailW

end BtcLean.Impl.ISA.RV64.CoreWitness
