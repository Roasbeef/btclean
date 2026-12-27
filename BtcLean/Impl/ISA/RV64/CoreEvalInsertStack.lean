import BtcLean.Impl.ISA.RV64.CoreEvalInsertMoved

/-!
  # An insertion into a full stack from entry to return on RV64

  Checked claims:
  * The stack has one more element at place `i` with the contents of the
    caller's vector, and all other elements are unchanged.
  * The new outer block has room for twice as many headers. The old one
    has been released.
  * At most two requests are used, and their blocks were free before.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base m start heap : Memory}
  {cell sp back vec out item ptr array a guard : Word}
  {mine news : List (Word × Nat)} {i k cap c : Nat} {g : Nat → Word} {u v t : State}
  {rows : List StackRow} {bytes : List UInt8} {post : State → Prop}

/-- What a caller learns when the function returns. -/
def InsertNext (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (sp : Word) (g : Nat → Word)
    (back vec out : Word) (cap : Nat) (rows : List StackRow) (i : Nat) (bytes : List UInt8)
    (mine : List (Word × Nat)) (k : Nat) (start : Memory) : Prop :=
  ∀ v array a, CallSite (sp + 112#64) g back v → array.toNat % 8 = 0 →
    HeapTrail H (growRanges sp vec out cap) start v.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]) →
    HeapWork H S base v.mem (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k →
    StackVector v.mem vec array (grown rows.length) (insertRow rows i ⟨a, bytes.length, bytes⟩) →
    Served p lib post v

/-- The three pointers are stored and the function returns. -/
private theorem insertReturn (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr (readLE base cell 8) back g i
      rows.length bytes.length)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp (P.freedRegs array a) P.freed t)
    (work : HeapWork H S base t.mem (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) m t.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    (saved : Slots t.mem sp P.vals)
    (headers : RowsAt t.mem array (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (some : array ≠ 0) (even : array.toNat % 8 = 0)
    (next : InsertNext p H lib post S base sp g back vec out cap rows i bytes mine k m) :
    Served p lib post t := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have write : Span p.writable vec 24 := span_part ses.write h.inside ses.gap
  have length := insertRow_length (row := ⟨a, bytes.length, bytes⟩) h.place
  obtain ⟨w, path, siteW, keep, first, last, stop⟩ :=
    code.leave (r := t.regs) (codeW work) site.top site.kept saved (ses.canary work) write
      h.vecEven h.apart
  rw [← site.pc] at path
  have own : ∀ q ∈ [(vec, 24)], ∃ z ∈ S :: (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine), Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, h.inside⟩
  have owned : ∀ q ∈ [(vec, 24)], H.Owned t.mem q.1 q.2 := fun q mem => work.owned (own q mem)
  have trail1 := (trail.parts (rs := growRanges sp vec out cap) (by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, fun q mem => ?_⟩
    exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), .refl⟩)).changes keep owned
    (List.forall_mem_singleton.mpr ⟨(vec, 24), by simp [growRanges], .refl⟩)
  have fits : 24 * (insertRow rows i ⟨a, bytes.length, bytes⟩).length ≤
      24 * grown rows.length := by
    rw [length]
    unfold grown
    omega
  have pos : grown rows.length ≠ 0 := by unfold grown; omega
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by omega)]
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩)) : H.Owned t.mem b.1 b.2 ∧ Apart (vec, 24) b :=
    ⟨Heap.block_owned (work.live b (List.mem_append_left _ mem)),
      ((work.away b (List.mem_append_left _ mem)).mono_right h.inside).symm⟩
  have headers1 := headers.keeps (.changes keep owned) fits (by unfold grown; omega)
    (each _ block).1 (List.forall_mem_singleton.mpr (each _ block).2)
    (fun b mem => (each b (List.mem_append_right _ mem)).1)
    (List.forall_mem_singleton.mpr fun b mem => (each b (List.mem_append_right _ mem)).2)
  exact .code path (next w array a siteW even trail1 (work.changes keep own)
    ⟨first, by rw [length]; exact last, stop, by omega, by unfold grown; omega,
      ⟨fun eq => absurd eq pos, fun eq => absurd eq some⟩, headers1⟩)

/-- The new blocks in the order of the larger stack. -/
private theorem insert_order (rest : List (Word × Nat)) :
    (scriptBlocks a bytes.length ++ (array, 24 * grown rows.length) :: (rowBlocks rows ++
      rest)).Perm (stackBlocks array (grown rows.length)
        (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ rest) := by
  rw [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by unfold grown; omega)]
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  rw [← List.append_assoc]
  exact ((rowBlocks_insert rows i ⟨a, bytes.length, bytes⟩).symm).append_right _

/-- The sized delete takes the old outer block. -/
private theorem insertFree (ses : Session p H lib S base cell) (frame : StackFrame S 4096 112 sp)
    (small : rows.length ≤ 4000256) (le : i ≤ rows.length) (some : cap ≠ 0) (few : cap ≤ 4000256)
    (fits : ∀ v ∈ P.vals, (v.1 - 8#64).toNat + 8 ≤ 104) (even : P.freed.toNat % 2 = 0)
    {q : Nat → Word} (call : Calling sp q heap (HeapService.delete).base P.freed t)
    (arg : t.regs 10 = out) (count : t.regs 11 = word (24 * cap))
    (work : HeapWork H S base t.mem ((out, 24 * cap) :: (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine)) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start t.mem news)
    (saved : Slots t.mem sp P.vals)
    (headers : RowsAt t.mem array (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (next : ∀ w, CallSite sp q P.freed w →
      HeapWork H S base w.mem (stackBlocks array (grown rows.length)
        (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k →
      HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start w.mem news →
      Slots w.mem sp P.vals →
      RowsAt w.mem array (insertRow rows i ⟨a, bytes.length, bytes⟩) → Served p lib post w) :
    Served p lib post t := by
  refine destroyBlock ses frame (by decide) call even work (by omega) trail
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩
    ⟨(out, 24 * cap), by simp [blocks_some (show 24 * cap ≠ 0 by omega)], .refl⟩ arg count
    fun w site keep workW trailW => ?_
  have low : Part (callRange sp) S := frame.slot _ _ (by decide)
  have far : SlotsApart (18446744073709547520#64, 4096) (8#64, 104) := by decide
  have own := grow_slots (rs := [(out, 24 * cap), callRange sp]) frame work 8#64 104 (by decide)
    (List.forall_mem_cons.mpr ⟨(work.away _ List.mem_cons_self).mono_right
      (frame.slot _ _ (by decide)), List.forall_mem_singleton.mpr far.spots⟩)
  have length := insertRow_length (row := ⟨a, bytes.length, bytes⟩) le
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩)) :
      H.Owned t.mem b.1 b.2 ∧ ∀ q ∈ [(out, 24 * cap), callRange sp], Apart q b := by
    have mem' : b ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine := List.mem_append_left _ mem
    exact ⟨Heap.block_owned (work.live b (List.mem_cons_of_mem _ mem')),
      List.forall_mem_cons.mpr ⟨(List.pairwise_cons.mp work.apart).1 b mem',
        List.forall_mem_singleton.mpr
          ((work.away b (List.mem_cons_of_mem _ mem')).mono_right low).symm⟩⟩
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by unfold grown; omega)]
  exact next w site workW trailW (saved.keeps keep own.1 own.2 fits)
    (headers.keeps keep (size := 24 * grown rows.length) (by
        rw [length]
        unfold grown
        omega) (by unfold grown; omega) (each _ block).1 (each _ block).2
      (fun b mem => (each b (List.mem_append_right _ mem)).1)
      fun q mem b mem' => (each b (List.mem_append_right _ mem')).2 q mem)

/-- The old headers move, and the old block is released. -/
private theorem insertRelease (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr (readLE base cell 8) back g i
      rows.length bytes.length) (frame : StackFrame S 4096 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes) {j : Nat}
    (work : HeapWork H S base m (stackBlocks out cap rows ++ mine) j)
    (filled : InsertFilled H P S base m sp rows.length i bytes
      (stackBlocks out cap rows ++ mine) k array a v)
    (next : InsertNext p H lib post S base sp g back vec out cap rows i bytes mine k m) :
    Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have old := h.kept frame work (filled.trail.keeps.mono (by simp))
  have ownArray : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have headPart : Part (array, 24 * (rows.length + 1)) (array, 24 * grown rows.length) :=
    Part.head (by dsimp only [grown]; omega)
  have fill : Span p.writable array (24 * (rows.length + 1)) :=
    ses.writable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ ownArray, headPart⟩
  have vecRead : Span p.readable vec 24 := span_part ses.read h.inside ⟨_, ses.last⟩
  have arrayVec : Apart (array, 24 * grown rows.length) (vec, 24) :=
    (filled.work.away _ ownArray).mono_right h.inside
  have stopPart : Part (vec + 16#64, 8) (vec, 24) := Part.at_ (s := (vec, 24)) 16#64 8
    (show (16#64 : Word).toNat + 8 ≤ 24 by decide)
  have null : rows.length = 0 ↔ out = 0 := h.full ▸ old.null
  have outRead : Span p.readable out (24 * rows.length) ∧
      DisjointRead array (24 * (rows.length + 1)) out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · have := out.isLt
      rw [none, Nat.mul_zero]
      exact ⟨⟨by omega, fun i lt => absurd lt (Nat.not_lt_zero _)⟩,
        fun i lt => absurd lt (Nat.not_lt_zero _)⟩
    · have mem : (out, 24 * rows.length) ∈ stackBlocks out cap rows := by
        rw [h.full]
        exact List.mem_append_left _ (by
          rw [blocks_some (by have := h.full; omega)]; exact List.mem_singleton_self _)
      refine ⟨ses.readable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))), .refl⟩, ?_⟩
      obtain ⟨-, right, -⟩ := List.pairwise_append.mp filled.work.apart
      exact (((List.pairwise_cons.mp right).1 _ (List.mem_append_left _ mem)).mono headPart).reads
  have moved := fun heap => InsertFilled.moved (heap := heap) filled old h.place h.full h.small
    h.short
  have own : ∀ q ∈ [(array, 24 * grown rows.length)], ∃ z ∈ S :: (scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)), Part q z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ ownArray, .refl⟩
  obtain ⟨t, path, move, rest⟩ := code.move (r := v.regs) (fun heap keep => codeW
    (filled.work.changes (keep.parts (List.forall_mem_singleton.mpr
      ⟨_, List.mem_singleton_self _, headPart⟩)) own)) filled.site.top filled.site.kept filled.even
    h.outEven h.vecEven fill outRead.1 outRead.2 null vecRead
    ((arrayVec.mono headPart).mono_right stopPart).reads
    (by have := old.stop; rwa [← h.full] at this)
  rw [← filled.site.pc] at path
  obtain ⟨keepH, headers⟩ := moved t.mem move
  have workH := filled.work.changes keepH own
  have trailH := (filled.trail.changes keepH (fun q mem => filled.work.owned (own q mem))
    (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)).parts
      (rs := growRange sp :: scriptBlocks out (24 * cap))
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩)
  have savedH := filled.saved.changes keepH (lo := 8#64) (n := 104)
    (Clear.apart (r := (sp + 8#64, 104)) (List.forall_mem_singleton.mpr
      ((filled.work.away _ ownArray).mono_right (frame.slot _ _ (by decide))))) code.fits
  refine .code path ?_
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at rest
    have empty : stackBlocks out cap rows = rowBlocks rows := by
      simp [stackBlocks, scriptBlocks, ← h.full, none]
    rw [empty] at workH
    exact insertReturn ses codeW code h rest (workH.perm (insert_order mine)) trailH savedH
      headers filled.some filled.even next
  rw [ite_eq_right none] at rest
  obtain ⟨call, arg, count⟩ := rest
  have pos : cap ≠ 0 := h.full ▸ none
  have order := workH.perm (rest := (out, 24 * cap) :: (stackBlocks array (grown rows.length)
    (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine)) (by
      rw [stackBlocks, blocks_some (show 24 * cap ≠ 0 by omega)]
      refine List.Perm.trans ?_ (List.Perm.cons _ (insert_order mine))
      refine ((List.Perm.swap _ _ _).append_left _).trans List.perm_middle)
  exact insertFree ses frame small h.place pos h.small code.fits code.even.2.2.2 call arg
    (h.full ▸ count) order trailH savedH headers fun w site work1 trail1 saved1 headers1 =>
      insertReturn ses codeW code h site work1 trail1 saved1 headers1 filled.some filled.even next

/-- The insertion from entry to return. -/
theorem insertStack (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr (readLE base cell 8) back g i
      rows.length bytes.length) (frame : StackFrame S 4096 112 sp)
    (h : Insertion p H S sp u.mem vec out cap rows i item ptr c bytes)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (enter : CheckedArrives p u (fun t =>
      Calling sp P.outerRegs t.mem (HeapService.new).base P.outerBack t ∧
      t.regs 10 = word (24 * grown rows.length) ∧ Changes [insertFrame sp] u.mem t.mem ∧
      Slots t.mem sp P.vals))
    (next : InsertNext p H lib post S base sp g back vec out cap rows i bytes mine k u.mem) :
    Served p lib post u :=
  insertFill ses codeW code frame h work enter fun _ _ _ filled =>
    insertRelease ses codeW code frame h work filled next

end BtcLean.Impl.ISA.RV64.CoreEval
