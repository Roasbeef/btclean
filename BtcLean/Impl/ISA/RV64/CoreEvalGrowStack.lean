import BtcLean.Impl.ISA.RV64.CoreEvalGrowMoved
import BtcLean.Impl.ISA.RV64.CoreEvalMoveLoop

/-!
  # A full script stack grows on RV64

  This is the growing insertion from entry to return. The interpreter
  calls it whenever the outer block has no room for one more header.

  Checked claims:
  * The stack has one more element with the contents of the caller's
    vector, and all other elements are unchanged.
  * The new outer block has room for twice as many headers. The old one
    has been released.
  * At most two requests are used, and their blocks were free before.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back vec out item ptr array a guard : Word}
  {j : Nat} {mine rs news : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u v t : State} {rows : List StackRow} {bytes : List UInt8}
  {post : State → Prop}

/-- What a caller learns when the function returns. -/
def Grown (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (sp : Word) (g : Nat → Word) (back vec out : Word)
    (cap : Nat) (rows : List StackRow) (bytes : List UInt8) (mine : List (Word × Nat)) (k : Nat)
    (start : Memory) : Prop :=
  ∀ v array a, CallSite (sp + 112#64) g back v → array.toNat % 8 = 0 →
    HeapTrail H (growRanges sp vec out cap) start v.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]) →
    HeapWork H S base v.mem (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k →
    StackVector v.mem vec array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) →
    Served p lib post v

/-- The three pointers are stored and the function returns. -/
private theorem growReturn (ses : Session p H lib S base cell) (linked : Linked p base)
    (frame : StackFrame S 4096 112 sp) (inside : Part (vec, 24) S)
    (apart : Apart (growRange sp) (vec, 24)) (vecEven : vec.toNat % 8 = 0)
    (small : rows.length ≤ 4000256) (evenBack : back.toNat % 2 = 0)
    (pc : t.pc = growEntry + 356) (hold : GrowHold sp vec out cell rows.length g t.regs)
    (r20 : t.regs 20 = array) (r23 : t.regs 23 = array + word (24 * (rows.length + 1)))
    (work : HeapWork H S base t.mem (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) u.mem t.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    (saved : Slots t.mem sp (growSaved g (readLE base cell 8) back))
    (headers : RowsAt t.mem array (rows ++ [⟨a, bytes.length, bytes⟩])) (some : array ≠ 0)
    (even : array.toNat % 8 = 0)
    (next : Grown p H lib post S base sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post t := by
  have write : Span p.writable vec 24 := span_part ses.write inside ses.gap
  obtain ⟨w, path, site, keep, first, last, stop⟩ :=
    growLeave (m := t.mem) (r := t.regs) (linked.work ses work) (frame.room ses) hold r20 r23
      write vecEven apart ses.tls (ses.canary work) (ses.away.mono inside) saved evenBack
  rw [← pc] at path
  have own : ∀ q ∈ [(vec, 24)], ∃ z ∈ S :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine), Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, inside⟩
  have owned : ∀ q ∈ [(vec, 24)], H.Owned t.mem q.1 q.2 := fun q mem => work.owned (own q mem)
  have trail1 := (trail.parts (rs := growRanges sp vec out cap) (by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, fun q mem => ?_⟩
    exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), .refl⟩)).changes keep owned
    (List.forall_mem_singleton.mpr ⟨(vec, 24), by simp [growRanges], .refl⟩)
  have fits : 24 * (rows ++ [(⟨a, bytes.length, bytes⟩ : StackRow)]).length ≤
      24 * grown rows.length := by
    simp only [List.length_append, List.length_singleton, grown]
    omega
  have pos : grown rows.length ≠ 0 := by unfold grown; omega
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by omega)]
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩])) : H.Owned t.mem b.1 b.2 ∧ Apart (vec, 24) b :=
    ⟨Heap.block_owned (work.live b (List.mem_append_left _ mem)),
      ((work.away b (List.mem_append_left _ mem)).mono_right inside).symm⟩
  have headers1 := headers.keeps (.changes keep owned) fits (by unfold grown; omega)
    (each _ block).1 (List.forall_mem_singleton.mpr (each _ block).2)
    (fun b mem => (each b (List.mem_append_right _ mem)).1)
    (List.forall_mem_singleton.mpr fun b mem => (each b (List.mem_append_right _ mem)).2)
  exact .code path (next w array a site even trail1 (work.changes keep own)
    ⟨first, by simpa using last, stop, by omega, by unfold grown; omega,
      ⟨fun eq => absurd eq pos, fun eq => absurd eq some⟩, headers1⟩)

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
private theorem growFree (ses : Session p H lib S base cell) (frame : StackFrame S 4096 112 sp)
    (small : rows.length ≤ 4000256) (some : cap ≠ 0) (few : cap ≤ 4000256)
    (pc : t.pc = (HeapService.delete).base) (link : t.regs 1 = growEntry + 356)
    (top : t.regs 2 = sp) (arg : t.regs 10 = out) (count : t.regs 11 = word (24 * cap))
    (work : HeapWork H S base t.mem ((out, 24 * cap) :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine)) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start t.mem news)
    (saved : Slots t.mem sp (growSaved g guard back))
    (headers : RowsAt t.mem array (rows ++ [⟨a, bytes.length, bytes⟩]))
    (next : ∀ w, CallSite sp t.regs (growEntry + 356) w →
      HeapWork H S base w.mem (stackBlocks array (grown rows.length)
        (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine) k →
      HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start w.mem news →
      Slots w.mem sp (growSaved g guard back) →
      RowsAt w.mem array (rows ++ [⟨a, bytes.length, bytes⟩]) → Served p lib post w) :
    Served p lib post t := by
  refine destroyBlock ses frame (by decide) ⟨pc, rfl, link, top, fun _ _ => rfl⟩ (by decide) work
    (by omega) trail ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩
    ⟨(out, 24 * cap), by simp [blocks_some (show 24 * cap ≠ 0 by omega)], .refl⟩ arg count
    fun w site keep workW trailW => ?_
  have low : Part (callRange sp) S := frame.slot _ _ (by decide)
  have far : SlotsApart (18446744073709547520#64, 4096) (8#64, 104) := by decide
  have own := grow_slots (rs := [(out, 24 * cap), callRange sp]) frame work 8#64 104 (by decide)
    (List.forall_mem_cons.mpr ⟨(work.away _ List.mem_cons_self).mono_right
      (frame.slot _ _ (by decide)), List.forall_mem_singleton.mpr far.spots⟩)
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩])) :
      H.Owned t.mem b.1 b.2 ∧ ∀ q ∈ [(out, 24 * cap), callRange sp], Apart q b := by
    have mem' : b ∈ stackBlocks array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) ++
      mine := List.mem_append_left _ mem
    exact ⟨Heap.block_owned (work.live b (List.mem_cons_of_mem _ mem')),
      List.forall_mem_cons.mpr ⟨(List.pairwise_cons.mp work.apart).1 b mem',
        List.forall_mem_singleton.mpr
          ((work.away b (List.mem_cons_of_mem _ mem')).mono_right low).symm⟩⟩
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by unfold grown; omega)]
  exact next w site workW trailW (saved.keeps keep own.1 own.2 (by simp [growSaved]))
    (headers.keeps keep (size := 24 * grown rows.length) (by
        simp only [List.length_append, List.length_singleton, grown]
        omega) (by unfold grown; omega) (each _ block).1 (each _ block).2
      (fun b mem => (each b (List.mem_append_right _ mem)).1)
      fun q mem b mem' => (each b (List.mem_append_right _ mem')).2 q mem)

/-- The old headers move, and the old block is released. -/
private theorem growRelease (ses : Session p H lib S base cell) (linked : Linked p base)
    (span : StaticWord p H S base spanAt 8 spanThird)
    (frame : StackFrame S 4096 112 sp)
    (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) j)
    (filled : GrowFilled H S base u.mem cell sp g (readLE base cell 8) back vec out cap rows
      bytes mine k array a v)
    (next : Grown p H lib post S base sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have size : 24 * rows.length ≤ 24 * grown rows.length := by unfold grown; omega
  have ownArray : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have place := place_inside (array := array) _ small
  have old := h.kept frame work filled.trail.keeps
  have code := linked.work ses filled.work
  have writes (r : Word × Nat) (part : Part r (array, 24 * grown rows.length)) :
      Span p.writable r.1 r.2 :=
    ses.writable filled.work ⟨_, List.mem_cons_of_mem _ ownArray, part⟩
  have moved := fun heap => filled.moved (heap := heap) old h.full h.small h.short
  have own : ∀ q ∈ [(array, 24 * grown rows.length)], ∃ z ∈ S :: (scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)), Part q z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ ownArray, .refl⟩
  have after {heap : Memory} (keepH : Changes [(array, 24 * grown rows.length)] v.mem heap) :=
    (And.intro (filled.work.changes keepH own) (And.intro
      ((filled.trail.changes keepH (fun q mem => filled.work.owned (own q mem))
        (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)).parts
          (rs := growRange sp :: scriptBlocks out (24 * cap))
          (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩))
      (filled.saved.changes keepH (lo := 8#64) (n := 104) (Clear.apart (r := (sp + 8#64, 104))
        (List.forall_mem_singleton.mpr ((filled.work.away _ ownArray).mono_right
          (frame.slot _ _ (by decide))))) (by simp [growSaved]))))
  by_cases none : rows.length = 0
  · have zero : out = 0 := old.null.mp (h.full ▸ none)
    subst zero
    have hold := filled.hold
    rw [none] at hold
    obtain ⟨t, path, holdT, t20, t23, pcT, mem⟩ := moveNone (m := v.mem) (r := v.regs) code hold
      filled.outer filled.place filled.block filled.size (writes (_, 24) place)
      (header_even filled.even _)
    rw [← filled.pc] at path
    obtain ⟨keepH, headers⟩ := moved t.mem (by
      rw [none] at mem ⊢
      rw [mem]
      exact ⟨fun _ _ _ => rfl, fun j lt => absurd lt (Nat.not_lt_zero j)⟩)
    obtain ⟨workH, trailH, wordsH⟩ := after keepH
    have empty : stackBlocks 0 cap rows = rowBlocks rows := by
      simp [stackBlocks, scriptBlocks, ← h.full, none]
    rw [empty] at workH
    exact .code path (growReturn ses linked frame h.inside h.apart h.vecEven small h.even pcT
      (none ▸ holdT) t20 (by rw [t23, none]) (workH.perm (grown_order mine)) trailH wordsH headers
      filled.some filled.even next)
  have pos : cap ≠ 0 := h.full ▸ none
  have outBlock : (out, 24 * rows.length) ∈ stackBlocks out cap rows := by
    simp [stackBlocks, blocks_some (show 24 * cap ≠ 0 by omega), h.full]
  have outRead : Span p.readable out (24 * rows.length) :=
    ses.readable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ outBlock))), .refl⟩
  have apart : DisjointRead array (24 * rows.length) out (24 * rows.length) :=
    (((List.pairwise_cons.mp (List.pairwise_append.mp filled.work.apart).2.1).1 _
      (List.mem_append_left _ outBlock)).mono (Part.head size)).reads
  obtain ⟨t, path1, pcT, moving, mem⟩ := moveSome (m := v.mem) (r := v.regs) code filled.hold
    filled.outer filled.place filled.block filled.size (writes (_, 24) place)
    (header_even filled.even _) (by omega) small
  rw [← filled.pc] at path1
  obtain ⟨⟨r2, r3, r4, r21, r27⟩, r8, r9, r18, r19, r20, r22, r15, r14⟩ := moving
  obtain ⟨w, path2, pcW, ⟨same, from_, to_⟩, move⟩ := moveAll (m := t.mem) (i := 0)
    (heap := t.mem) (regs := t.regs) (count := rows.length) (growRound (g := t.regs)
      (code.trace path1 .copy).2) (code.trace path1 .copy).1 (code.trace path1 .copy).2 outRead
    h.outEven (writes _ (Part.head size)) filled.even apart small (by omega) r22
    ⟨fun _ _ _ => rfl, fun j lt => absurd lt (Nat.not_lt_zero j)⟩
    ⟨fun _ _ => rfl, r15.trans (BitVec.add_zero _).symm, r14.trans (BitVec.add_zero _).symm⟩
  have kept (j : Nat) (mem : j ∈ 2 :: CoreSha.saved) {v : Word} (was : t.regs j = v) :
      w.regs j = v := (same j mem).trans was
  have movingW : StackCopy.Moving sp cell out (out + word (24 * rows.length))
      (word (grown rows.length)) array (out + word (24 * rows.length))
      (array + word (24 * rows.length)) (Btcd.RiscV.put g 10 vec) w.regs :=
    ⟨⟨kept 2 (by simp) r2, kept 3 (by simp [CoreSha.saved]) r3,
      kept 4 (by simp [CoreSha.saved]) r4, kept 21 (by simp [CoreSha.saved]) r21,
      kept 27 (by simp [CoreSha.saved]) r27⟩, kept 8 (by simp [CoreSha.saved]) r8,
      kept 9 (by simp [CoreSha.saved]) r9, kept 18 (by simp [CoreSha.saved]) r18,
      kept 19 (by simp [CoreSha.saved]) r19, kept 20 (by simp [CoreSha.saved]) r20,
      kept 22 (by simp [CoreSha.saved]) r22, from_.trans r22, to_⟩
  obtain ⟨keepH, headers⟩ := moved w.mem (mem ▸ move)
  obtain ⟨workH, trailH, wordsH⟩ := after keepH
  obtain ⟨z, path3, holdZ, z20, z23, pcZ, link, memZ, arg, count⟩ := moveRelease (m := w.mem)
    (r := w.regs) (linked.work ses workH) movingW (by omega) small (mt old.null.mpr pos)
    (span.now workH) span.read (span_part ses.read h.inside ⟨_, ses.last⟩) h.vecEven (by
      rw [h.full, ← old.stop]
      exact keepH.read (Clear.apart (r := (vec + 16#64, 8)) (List.forall_mem_singleton.mpr
        ((filled.work.away _ ownArray).mono_right ((Part.at_ (s := (vec, 24)) 16#64 8
          (by decide : (16#64 : Word).toNat + 8 ≤ 24)).trans h.inside)))))
  rw [show growEntry + BitVec.ofNat 64 210 = t.pc from pcT.symm] at path2
  rw [show growEntry + 230 = w.pc from pcW.symm] at path3
  refine .code (path1.trans (path2.trans path3)) ?_
  have order := workH.perm (rest := (out, 24 * cap) :: (stackBlocks array (grown rows.length)
    (rows ++ [⟨a, bytes.length, bytes⟩]) ++ mine)) (by
      rw [stackBlocks, blocks_some (show 24 * cap ≠ 0 by omega)]
      refine List.Perm.trans ?_ (List.Perm.cons _ (grown_order mine))
      refine ((List.Perm.swap _ _ _).append_left _).trans List.perm_middle)
  rw [← memZ] at order trailH wordsH headers
  exact growFree ses frame small pos h.small pcZ link holdZ.all.1 arg (h.full ▸ count) order trailH
    wordsH headers fun w site work1 trail1 saved1 headers1 =>
      growReturn ses linked frame h.inside h.apart h.vecEven small h.even site.pc
        (holdZ.returned site) ((site.kept 20 (by simp [saved])).trans z20)
        ((site.kept 23 (by simp [saved])).trans z23) work1 trail1 saved1 headers1 filled.some
        filled.even next

/-- The growing insertion from entry to return. -/
theorem growStack (ses : Session p H lib S base cell) (linked : Linked p base)
    (ratio : StaticWord p H S base thirdAt 8 third) (limit : StaticWord p H S base mostAt 8 most)
    (span : StaticWord p H S base spanAt 8 spanThird) (frame : StackFrame S 4096 112 sp)
    (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (next : Grown p H lib post S base sp g back vec out cap rows bytes mine k u.mem) :
    Served p lib post u :=
  growStart ses linked ratio limit frame h work
    fun _ pc hold r23 r24 some even work1 trail words =>
      growFill ses linked frame h pc hold r23 r24 some even work1 trail words fun _ _ _ filled =>
        growRelease ses linked span frame h work filled next

end BtcLean.Impl.ISA.RV64.CoreEval
