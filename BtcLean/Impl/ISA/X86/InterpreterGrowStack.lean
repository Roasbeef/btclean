import BtcLean.Impl.ISA.X86.InterpreterGrowMoved

/-!
  # A full script stack grows on x86-64

  This is the growing insertion from entry to return. The interpreter
  calls it whenever the outer block has no room for one more header.

  Checked claims:
  * The stack has one more element with the contents of the caller's
    vector, and all other elements are unchanged.
  * The new outer block has room for twice as many headers. The old one
    has been released.
  * At most two requests are used, and their blocks were free before. The
    request for the outer block counts by its size.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp back vec out item ptr array a guard : Word}
  {mine news : List (Word × Nat)} {k j cap c : Nat} {g : Nat → Word} {u v t : State}
  {rows : List StackRow} {row : StackRow} {bytes : List UInt8} {post : State → Prop}

/-- What a caller learns when the function returns. -/
def Grown (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (fs sp : Word) (g : Nat → Word) (back vec out : Word)
    (cap : Nat) (rows : List StackRow) (bytes : List UInt8) (mine : List (Word × Nat)) (k : Nat)
    (start : Memory) : Prop :=
  ∀ v array a, CallSite (sp + 112#64) fs g back v →
    HeapTrail H (growRanges sp vec out cap) start v.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]) →
    HeapWork H S base v.mem (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k →
    StackVector v.mem vec array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) →
    Served p lib post v

/-- The three pointers are stored and the function returns. -/
private theorem growReturn (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp) (inside : Part (vec, 24) S)
    (apart : Apart (growRange sp) (vec, 24)) (small : rows.length ≤ 4000256)
    (user : back.toNat < 2 ^ 47)
    (site : CallSite sp fs (growing out vec (array + word (24 * (rows.length + 1))) array
      rows.length) (growEntry + 433) t)
    (work : HeapWork H S base t.mem (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) u.mem t.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    (room : readLE t.mem (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots t.mem sp (growSaved g (readLE base (fs + 40#64) 8) back))
    (headers : RowsAt t.mem array (rows ++ [⟨a, bytes.length, bytes⟩])) (some : array ≠ 0)
    (next : Grown p H lib post S base fs sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post t := by
  have space := frame.room ses (by decide)
  have write : UserSpan p.writable vec 24 := span_part ses.write inside (by decide : 24 < 2 ^ 47)
  have code := linked.work ses work
  obtain ⟨pcT, r, f, mT, fsT⟩ := t
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, ⟨pc1, r1, f1, m1, fs1⟩, path1, pcE, top1, tls1, keep, first, last, stop⟩ :=
    growInstall (f := f) code space top kept room write
  dsimp only at *
  subst pcE tls1
  have own : ∀ q ∈ [(vec, 24)], ∃ z ∈ S :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine), Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, inside⟩
  have owned : ∀ q ∈ [(vec, 24)], H.Owned mT q.1 q.2 := fun q mem => work.owned (own q mem)
  have work1 := work.changes keep own
  have trail1 := (trail.parts (rs := growRanges sp vec out cap) (by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, fun q mem => ?_⟩
    exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), .refl⟩)).changes keep owned
    (List.forall_mem_singleton.mpr ⟨(vec, 24), by simp [growRanges], .refl⟩)
  have saved1 := saved.changes keep (lo := 40#64) (n := 72)
    (Clear.apart (r := (sp + 40#64, 72)) (List.forall_mem_singleton.mpr
      (apart.symm.mono_right (growRange_slot _ _ (by decide))))) (by simp [growSaved])
  have fits : 24 * (rows ++ [(⟨a, bytes.length, bytes⟩ : StackRow)]).length ≤
      24 * grown rows.length := by
    simp only [List.length_append, List.length_singleton, grown]
    omega
  have pos : grown rows.length ≠ 0 := by unfold grown; omega
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by omega)]
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩])) : H.Owned mT b.1 b.2 ∧ Apart (vec, 24) b :=
    ⟨Heap.block_owned (work.live b (List.mem_append_left _ mem)),
      ((work.away b (List.mem_append_left _ mem)).mono_right inside).symm⟩
  have headers1 := headers.keeps (.changes keep owned) fits (by unfold grown; omega)
    (each _ block).1 (List.forall_mem_singleton.mpr (each _ block).2)
    (fun b mem => (each b (List.mem_append_right _ mem)).1)
    (List.forall_mem_singleton.mpr fun b mem => (each b (List.mem_append_right _ mem)).2)
  obtain ⟨-, w, path2, pc2, top2, kept2, tls2, mem2⟩ :=
    growLeave (f := f1) (code.trace path1) space top1 ses.tls (ses.canary work1) saved1 user
  refine .code (path1.trans path2) (next w array a ⟨pc2, top2, kept2, tls2,
    path2.direction.trans (path1.direction.trans df)⟩ (mem2 ▸ trail1) (mem2 ▸ work1) ?_)
  rw [mem2]
  exact ⟨first, by simpa using last, stop, by omega, by unfold grown; omega,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq some⟩, headers1⟩

/-- The new blocks in the order of the grown stack. -/
private theorem grown_order (rest : List (Word × Nat)) :
    (scriptBlocks a bytes.length ++ (array, 24 * grown rows.length) :: (rowBlocks rows ++
      rest)).Perm (stackBlocks array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) ++
        rest) := by
  rw [stackBlocks, rowBlocks_snoc, blocks_some (show 24 * grown rows.length ≠ 0 by
    unfold grown; omega)]
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  change (scriptBlocks a bytes.length ++ (rowBlocks rows ++ rest)).Perm
    ((rowBlocks rows ++ scriptBlocks a bytes.length) ++ rest)
  rw [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

/-- The sized delete takes the old outer block. -/
private theorem growFree (ses : Session p H lib S base fs) (frame : StackFrame S 4104 112 sp)
    {q : Nat → Word} {heap start : Memory} (small : rows.length ≤ 4000256) (some : cap ≠ 0)
    (few : cap ≤ 4000256)
    (call : Calling sp fs q heap (HeapService.delete).base (growEntry + 433) t)
    (df : t.directionFlag = false) (arg : t.regs 7 = out) (count : t.regs 6 = word (24 * cap))
    (work : HeapWork H S base heap ((out, 24 * cap) :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine)) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start heap news)
    (room : readLE heap (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots heap sp (growSaved g guard back))
    (headers : RowsAt heap array (rows ++ [⟨a, bytes.length, bytes⟩]))
    (next : ∀ w, CallSite sp fs q (growEntry + 433) w →
      HeapWork H S base w.mem (stackBlocks array (grown rows.length)
        (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k →
      HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start w.mem news →
      readLE w.mem (sp + 16#64) 8 = word (grown rows.length) →
      Slots w.mem sp (growSaved g guard back) →
      RowsAt w.mem array (rows ++ [⟨a, bytes.length, bytes⟩]) → Served p lib post w) :
    Served p lib post t := by
  have links : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
      (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤ 4104 + 112 := by decide
  have keepT := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have ownedT := frame.owned work links
  have workT := frame.changes work keepT links
  have trailT := trail.changes keepT ownedT (fun q mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩)
  refine destroyBlock ses frame (by decide) (by decide) call df (by decide) workT (by omega) trailT
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩
    ⟨(out, 24 * cap), by simp [blocks_some (show 24 * cap ≠ 0 by omega)], .refl⟩ arg count
    fun w site keepW workW trailW => ?_
  have keepAll : H.Keeps [growLow sp, (out, 24 * cap)] heap w.mem := by
    refine ((Heap.Keeps.changes keepT ownedT).parts fun q mem => ?_).trans (keepW.parts ?_)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.mem_singleton.mp own
      exact ⟨growLow sp, by simp, Part.offsets (by decide)⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_, by simp, .refl⟩,
        List.forall_mem_singleton.mpr ⟨growLow sp, by simp, Part.offsets (by decide)⟩⟩
  have low : Part (growLow sp) S := frame.slot _ _ (by decide)
  have slot (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (far : SlotsApart (18446744073709547512#64, 4104) (o, n)) :
      H.Owned heap (sp + o) n ∧ Clear [growLow sp, (out, 24 * cap)] (sp + o) n :=
    grow_slots frame work o n fit (List.forall_mem_cons.mpr ⟨far.spots,
      List.forall_mem_singleton.mpr ((work.away _ List.mem_cons_self).mono_right
        (frame.slot o n fit))⟩)
  have slot16 := slot 16#64 8 (by decide) (by decide)
  have slot40 := slot 40#64 72 (by decide) (by decide)
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩])) :
      H.Owned heap b.1 b.2 ∧ ∀ q ∈ [growLow sp, (out, 24 * cap)], Apart q b := by
    have mem' : b ∈ stackBlocks array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) ++
      mine := List.mem_append_left _ mem
    exact ⟨Heap.block_owned (work.live b (List.mem_cons_of_mem _ mem')),
      List.forall_mem_cons.mpr ⟨((work.away b (List.mem_cons_of_mem _ mem')).mono_right low).symm,
        List.forall_mem_singleton.mpr ((List.pairwise_cons.mp work.apart).1 b mem')⟩⟩
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by unfold grown; omega)]
  exact next w site workW trailW ((keepAll.read slot16.1 slot16.2).trans room)
    (saved.keeps keepAll slot40.1 slot40.2 (by simp [growSaved]))
    (headers.keeps keepAll (size := 24 * grown rows.length) (by
        simp only [List.length_append, List.length_singleton, grown]
        omega) (by unfold grown; omega) (each _ block).1 (each _ block).2
      (fun b mem => (each b (List.mem_append_right _ mem)).1)
      fun q mem b mem' => (each b (List.mem_append_right _ mem')).2 q mem)

/-- The old headers move, and the old block is released. -/
private theorem growRelease (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp)
    (h : GrowCall p H S fs sp g m back vec out cap rows item ptr c bytes u)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) j)
    (filled : GrowFilled H S base u.mem fs sp g (readLE base (fs + 40#64) 8) back vec out cap rows
      bytes mine k array a v)
    (next : Grown p H lib post S base fs sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post v := by
  have room := frame.room ses (by decide)
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have size : 24 * rows.length ≤ 24 * grown rows.length := by unfold grown; omega
  have ownArray : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have place := place_inside (array := array) _ small
  have large : 24 * grown rows.length < 2 ^ 47 := by unfold grown; omega
  have old := h.kept frame work (filled.trail.keeps)
  have code := linked.work ses filled.work
  have writes (r : Word × Nat) (part : Part r (array, 24 * grown rows.length))
      (le : r.2 < 2 ^ 47) : UserSpan p.writable r.1 r.2 :=
    ses.writable filled.work ⟨_, List.mem_cons_of_mem _ ownArray, part⟩ le
  have vecRead : UserSpan p.readable vec 24 := span_part ses.read h.inside (by decide : 24 < 2 ^ 47)
  have arrayVec : Apart (array, 24 * grown rows.length) (vec, 24) :=
    (filled.work.away _ ownArray).mono_right h.inside
  have stopPart : Part (vec + 16#64, 8) (vec, 24) := Part.at_ (s := (vec, 24)) 16#64 8
    (by decide : (16#64 : Word).toNat + 8 ≤ 24)
  have null : rows.length = 0 ↔ out = 0 := by rw [h.full]; exact old.null
  have outBlock (some : rows.length ≠ 0) : (out, 24 * rows.length) ∈ stackBlocks out cap rows := by
    simp [stackBlocks, blocks_some (show 24 * cap ≠ 0 by have := h.full; omega), h.full]
  have outRead : UserSpan p.readable out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none, null.mp none]
      exact ⟨by decide, fun i lt => by omega⟩
    · exact ses.readable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (outBlock none)))), .refl⟩
        (by dsimp only; omega)
  have apart : DisjointRead array (24 * rows.length) out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none]
      exact fun i lt => by omega
    · have right := (List.pairwise_append.mp filled.work.apart).2.1
      exact (((List.pairwise_cons.mp right).1 _ (List.mem_append_left _ (outBlock none))).mono
        (Part.head size)).reads
  have placeEnd : Part (array + word (24 * rows.length) + 8#64, 8)
      (array, 24 * grown rows.length) :=
    (Part.at_ (s := (array + word (24 * rows.length), 24)) 8#64 8
      (by decide : (8#64 : Word).toNat + 8 ≤ 24)).trans place
  have write8 := writes _ placeEnd (by decide : 8 < 2 ^ 47)
  have fill := writes _ (Part.head size) (by dsimp only; omega)
  have moved := fun heap => filled.moved (heap := heap) old h.full h.small h.short
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨⟨pc, top, kept, tls, df⟩, block, length, workV, trailV, capV, savedV, -, -, -, -, some⟩ :=
    filled
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, move, rest⟩ := growMove (f := f) code room top kept block length
    write8 fill outRead apart small null (vecRead.field 16 8 (by decide))
    ((arrayVec.mono placeEnd).mono_right stopPart).reads
    ((arrayVec.mono (Part.head size)).mono_right stopPart).reads
    (by have := old.stop; rwa [← h.full] at this)
  obtain ⟨keepH, headers⟩ := moved heap move
  have own : ∀ q ∈ [(array, 24 * grown rows.length)], ∃ z ∈ S :: (scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)), Part q z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ ownArray, .refl⟩
  have workH := workV.changes keepH own
  have trailH := (trailV.changes keepH (fun q mem => workV.owned (own q mem))
    (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)).parts
      (rs := growRange sp :: scriptBlocks out (24 * cap))
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩)
  have clear (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216) :
      Clear [(array, 24 * grown rows.length)] (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_singleton.mpr
      ((workV.away _ ownArray).mono_right (frame.slot o n fit)))
  have capH := (keepH.read (clear 16#64 8 (by decide))).trans capV
  have savedH := savedV.changes keepH (clear 40#64 72 (by decide)) (by simp [growSaved])
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pc1, top1, tls1, kept1, mem⟩ := rest
    have empty : stackBlocks out cap rows = rowBlocks rows := by
      simp [stackBlocks, scriptBlocks, ← h.full, none]
    rw [empty] at workH
    exact growReturn ses linked frame h.inside h.apart small user ⟨pc1, top1, kept1, tls1, dfT⟩
      (mem ▸ workH.perm (grown_order mine)) (mem ▸ trailH) (mem ▸ capH) (mem ▸ savedH)
      (mem ▸ headers) some next
  rw [ite_eq_right none] at rest
  obtain ⟨call, arg, count⟩ := rest
  have pos : cap ≠ 0 := h.full ▸ none
  have order := workH.perm (rest := (out, 24 * cap) :: (stackBlocks array (grown rows.length)
    (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine)) (by
      rw [stackBlocks, blocks_some (show 24 * cap ≠ 0 by omega)]
      refine List.Perm.trans ?_ (List.Perm.cons _ (grown_order mine))
      refine ((List.Perm.swap _ _ _).append_left _).trans List.perm_middle)
  exact growFree ses frame small pos h.small call dfT arg (h.full ▸ count) order trailH capH savedH
    headers fun w site work1 trail1 cap1 saved1 headers1 =>
      growReturn ses linked frame h.inside h.apart small user site work1 trail1 cap1 saved1
        headers1 some next

/-- The growing insertion from entry to return. -/
theorem growStack (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp)
    (h : GrowCall p H S fs sp g m back vec out cap rows item ptr c bytes u)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (next : Grown p H lib post S base fs sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post u :=
  growStart ses linked frame h work fun _ site some work1 trail itemAt capAt saved =>
    growFill ses linked frame h site some work1 trail itemAt capAt saved fun _ _ _ filled =>
      growRelease ses linked frame h user work filled next

end BtcLean.Impl.ISA.X86.Interpreter
