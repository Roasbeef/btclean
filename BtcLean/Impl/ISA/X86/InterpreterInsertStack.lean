import BtcLean.Impl.ISA.X86.InterpreterGrowStack
import BtcLean.Impl.ISA.X86.InterpreterInsertMoved

/-!
  # An insertion into a full stack from entry to return on x86-64

  Checked claims:
  * The stack has one more element at place `i` with the contents of the
    caller's vector, and all other elements are unchanged.
  * The new outer block has room for twice as many headers. The old one
    has been released.
  * At most two requests are used, and their blocks were free before.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base m start heap : Memory}
  {fs sp back vec out item ptr array a guard : Word}
  {mine news : List (Word × Nat)} {size i k cap c : Nat} {g : Nat → Word} {u v t : State}
  {rows : List StackRow} {bytes : List UInt8} {post : State → Prop}

/-- What a caller learns when the function returns. -/
def InsertNext (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (fs sp : Word) (size : Nat) (g : Nat → Word)
    (back vec out : Word) (cap : Nat) (rows : List StackRow) (i : Nat) (bytes : List UInt8)
    (mine : List (Word × Nat)) (k : Nat) (start : Memory) : Prop :=
  ∀ v array a, CallSite (sp + BitVec.ofNat 64 size) fs g back v →
    HeapTrail H (growRanges sp vec out cap) start v.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]) →
    HeapWork H S base v.mem (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k →
    StackVector v.mem vec array (grown rows.length) (insertRow rows i ⟨a, bytes.length, bytes⟩) →
    Served p lib post v

/-- The three pointers are stored and the function returns. -/
private theorem insertReturn (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr (readLE base (fs + 40#64) 8) back g size i
      rows.length bytes.length)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp fs (P.freedRegs array) P.freed t)
    (work : HeapWork H S base t.mem (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) m t.mem
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    (saved : Slots t.mem sp P.filledVals)
    (headers : RowsAt t.mem array (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (some : array ≠ 0)
    (next : InsertNext p H lib post S base fs sp size g back vec out cap rows i bytes mine k m) :
    Served p lib post t := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have write : UserSpan p.writable vec 24 := span_part ses.write h.inside (by decide : 24 < 2 ^ 47)
  have codeT := codeW work
  have canary := ses.canary work
  have length := insertRow_length (row := ⟨a, bytes.length, bytes⟩) h.place
  obtain ⟨pcT, r, f, mT, fsT⟩ := t
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pcW, topW, keptW, tlsW, keep, first, last, stop⟩ :=
    code.leave (f := f) codeT top kept saved canary write h.apart
  have own : ∀ q ∈ [(vec, 24)], ∃ z ∈ S :: (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine), Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, h.inside⟩
  have owned : ∀ q ∈ [(vec, 24)], H.Owned mT q.1 q.2 := fun q mem => work.owned (own q mem)
  have work1 := work.changes keep own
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
      (insertRow rows i ⟨a, bytes.length, bytes⟩)) : H.Owned mT b.1 b.2 ∧ Apart (vec, 24) b :=
    ⟨Heap.block_owned (work.live b (List.mem_append_left _ mem)),
      ((work.away b (List.mem_append_left _ mem)).mono_right h.inside).symm⟩
  have headers1 := headers.keeps (.changes keep owned) fits (by unfold grown; omega)
    (each _ block).1 (List.forall_mem_singleton.mpr (each _ block).2)
    (fun b mem => (each b (List.mem_append_right _ mem)).1)
    (List.forall_mem_singleton.mpr fun b mem => (each b (List.mem_append_right _ mem)).2)
  refine .code path (next w array a ⟨pcW, topW, keptW, tlsW, path.direction.trans df⟩ trail1 work1
    ?_)
  exact ⟨first, by rw [length]; exact last, stop, by omega, by unfold grown; omega,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq some⟩, headers1⟩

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
private theorem insertFree (ses : Session p H lib S base fs) (frame : StackFrame S 4104 112 sp)
    (small : rows.length ≤ 4000256) (le : i ≤ rows.length) (some : cap ≠ 0) (few : cap ≤ 4000256)
    (fits : ∀ v ∈ P.filledVals, (v.1 - 0#64).toNat + 8 ≤ 112) (user : P.freed.toNat < 2 ^ 47)
    {q : Nat → Word} (call : Calling sp fs q heap (HeapService.delete).base P.freed t)
    (df : t.directionFlag = false) (arg : t.regs 7 = out) (count : t.regs 6 = word (24 * cap))
    (work : HeapWork H S base heap ((out, 24 * cap) :: (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine)) k)
    (trail : HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start heap news)
    (saved : Slots heap sp P.filledVals)
    (headers : RowsAt heap array (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (next : ∀ w, CallSite sp fs q P.freed w →
      HeapWork H S base w.mem (stackBlocks array (grown rows.length)
        (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine) k →
      HeapTrail H (growRange sp :: scriptBlocks out (24 * cap)) start w.mem news →
      Slots w.mem sp P.filledVals →
      RowsAt w.mem array (insertRow rows i ⟨a, bytes.length, bytes⟩) → Served p lib post w) :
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
  refine destroyBlock ses frame (by decide) (by decide) call df user workT (by omega) trailT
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
  have slots := grow_slots frame work 0#64 112 (by decide) (rs := [growLow sp, (out, 24 * cap)])
    (List.forall_mem_cons.mpr ⟨(show SlotsApart (18446744073709547512#64, 4104) (0#64, 112) by
      decide).spots, List.forall_mem_singleton.mpr ((work.away _ List.mem_cons_self).mono_right
        (frame.slot _ _ (by decide)))⟩)
  have length := insertRow_length (row := ⟨a, bytes.length, bytes⟩) le
  have each (b : Word × Nat) (mem : b ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩)) :
      H.Owned heap b.1 b.2 ∧ ∀ q ∈ [growLow sp, (out, 24 * cap)], Apart q b := by
    have mem' : b ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine := List.mem_append_left _ mem
    exact ⟨Heap.block_owned (work.live b (List.mem_cons_of_mem _ mem')),
      List.forall_mem_cons.mpr ⟨((work.away b (List.mem_cons_of_mem _ mem')).mono_right low).symm,
        List.forall_mem_singleton.mpr ((List.pairwise_cons.mp work.apart).1 b mem')⟩⟩
  have block : (array, 24 * grown rows.length) ∈ stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) := by
    simp [stackBlocks, blocks_some (show 24 * grown rows.length ≠ 0 by unfold grown; omega)]
  exact next w site workW trailW (saved.keeps keepAll slots.1 slots.2 fits)
    (headers.keeps keepAll (size := 24 * grown rows.length) (by
        rw [length]
        unfold grown
        omega) (by unfold grown; omega) (each _ block).1 (each _ block).2
      (fun b mem => (each b (List.mem_append_right _ mem)).1)
      fun q mem b mem' => (each b (List.mem_append_right _ mem')).2 q mem)

/-- The old headers move, and the old block is released. -/
private theorem insertRelease (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr (readLE base (fs + 40#64) 8) back g size i
      rows.length bytes.length) (frame : StackFrame S 4104 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes) {j : Nat}
    (work : HeapWork H S base m (stackBlocks out cap rows ++ mine) j)
    (filled : InsertFilled H P S base m fs sp rows.length i bytes
      (stackBlocks out cap rows ++ mine) k array a v)
    (next : InsertNext p H lib post S base fs sp size g back vec out cap rows i bytes mine k m) :
    Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have fits := code.fits
  simp only [List.forall_mem_append] at fits
  have old := h.kept frame work (filled.trail.keeps.mono (by simp))
  have ownArray : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have some := filled.some
  have cells : rows.length + 1 ≤ grown rows.length := by unfold grown; omega
  have big : grown rows.length ≤ 8000512 := by unfold grown; omega
  have place := middle_inside (array := array) h.place small
  have placeEnd : Part (array + word (24 * i) + 8#64, 8) (array, 24 * grown rows.length) :=
    (Part.at_ (s := (array + word (24 * i), 24)) 8#64 8
      (show (8#64 : Word).toNat + 8 ≤ 24 by decide)).trans place
  have write8 : UserSpan p.writable (array + word (24 * i) + 8#64) 8 :=
    ses.writable filled.work (r := (_, 8)) ⟨_, List.mem_cons_of_mem _ ownArray, placeEnd⟩
      (by decide : 8 < 2 ^ 47)
  have headPart : Part (array, 24 * (rows.length + 1)) (array, 24 * grown rows.length) :=
    Part.head (by omega)
  have fill : UserSpan p.writable array (24 * (rows.length + 1)) :=
    ses.writable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ ownArray, headPart⟩
      (by dsimp only; omega)
  have vecRead : UserSpan p.readable vec 24 := span_part ses.read h.inside (by decide : 24 < 2 ^ 47)
  have arrayVec : Apart (array, 24 * grown rows.length) (vec, 24) :=
    (filled.work.away _ ownArray).mono_right h.inside
  have stopPart : Part (vec + 16#64, 8) (vec, 24) := Part.at_ (s := (vec, 24)) 16#64 8
    (show (16#64 : Word).toNat + 8 ≤ 24 by decide)
  have null : rows.length = 0 ↔ out = 0 := h.full ▸ old.null
  have blocks : ∀ q ∈ scriptBlocks out (24 * cap), q ∈ stackBlocks out cap rows := fun q mem =>
    List.mem_append_left _ mem
  have outRead : UserSpan p.readable out (24 * rows.length) ∧
      DisjointRead array (24 * (rows.length + 1)) out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · have := out.isLt
      rw [none, Nat.mul_zero]
      exact ⟨⟨by omega, fun i lt => absurd lt (Nat.not_lt_zero _)⟩,
        fun i lt => absurd lt (Nat.not_lt_zero _)⟩
    · have size : 24 * rows.length = 24 * cap := by rw [h.full]
      have mem : (out, 24 * rows.length) ∈ stackBlocks out cap rows := by
        rw [size]
        exact blocks _ (by rw [blocks_some (by omega)]; exact List.mem_singleton_self _)
      have mem2 : (out, 24 * rows.length) ∈ scriptBlocks a bytes.length ++
          (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      refine ⟨ses.readable filled.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ mem2, .refl⟩
        (by dsimp only; omega), ?_⟩
      obtain ⟨-, right, -⟩ := List.pairwise_append.mp filled.work.apart
      exact (((List.pairwise_cons.mp right).1 _ (List.mem_append_left _ mem)).mono headPart).reads
  have moved := fun heap => InsertFilled.moved (heap := heap) filled old h.place h.full h.small
    h.short
  have codeV := codeW filled.work
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨site, df, workV, trailV, savedV, -, -, -, -, -⟩ := filled
  obtain ⟨pcE, topV, tlsV, -⟩ := id site
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, t, path, heap, move, rest⟩ := code.move (f := f) codeV site write8 fill outRead.1
    outRead.2 null (vecRead.field 16 8 (by decide)) ((arrayVec.mono headPart).mono_right
      stopPart).reads (by have := old.stop; rwa [← h.full] at this)
  obtain ⟨keepH, headers⟩ := moved heap move
  have own : ∀ q ∈ [(array, 24 * grown rows.length)], ∃ z ∈ S :: (scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)), Part q z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ ownArray, .refl⟩
  have workH := workV.changes keepH own
  have trailH := (trailV.changes keepH (fun q mem => workV.owned (own q mem))
    (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)).parts
      (rs := growRange sp :: scriptBlocks out (24 * cap))
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩)
  have savedH := savedV.changes keepH (lo := 0#64) (n := 112)
    (Clear.apart (r := (sp + 0#64, 112)) (List.forall_mem_singleton.mpr
      ((workV.away _ ownArray).mono_right (frame.slot _ _ (by decide))))) fits.2.2.2
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pc1, top1, tls1, kept1, mem⟩ := rest
    have empty : stackBlocks out cap rows = rowBlocks rows := by
      simp [stackBlocks, scriptBlocks, ← h.full, none]
    rw [empty] at workH
    exact insertReturn ses codeW code h ⟨pc1, top1, kept1, tls1, dfT⟩
      (mem ▸ workH.perm (insert_order mine)) (mem ▸ trailH) (mem ▸ savedH) (mem ▸ headers) some next
  rw [ite_eq_right none] at rest
  obtain ⟨call, arg, count⟩ := rest
  have pos : cap ≠ 0 := h.full ▸ none
  have order := workH.perm (rest := (out, 24 * cap) :: (stackBlocks array (grown rows.length)
    (insertRow rows i ⟨a, bytes.length, bytes⟩) ++ mine)) (by
      rw [stackBlocks, blocks_some (show 24 * cap ≠ 0 by omega)]
      refine List.Perm.trans ?_ (List.Perm.cons _ (insert_order mine))
      refine ((List.Perm.swap _ _ _).append_left _).trans List.perm_middle)
  exact insertFree ses frame small h.place pos h.small fits.2.2.2 code.user.2.2.2.1 call dfT arg
    (h.full ▸ count) order trailH savedH headers fun w site work1 trail1 saved1 headers1 =>
      insertReturn ses codeW code h site work1 trail1 saved1 headers1 some next

/-- The insertion from entry to return. -/
theorem insertStack (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr (readLE base (fs + 40#64) 8) back g size i
      rows.length bytes.length) (frame : StackFrame S 4104 112 sp)
    (h : Insertion p H S sp u.mem vec out cap rows i item ptr c bytes)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (df : u.directionFlag = false)
    (enter : CheckedArrives p u (fun t => ∃ m0,
      Calling sp fs P.outerRegs m0 (HeapService.new).base P.outerBack t ∧
      t.regs 7 = word (24 * grown rows.length) ∧ Changes [insertFrame sp] u.mem t.mem ∧
      Slots t.mem sp P.outerVals))
    (next : InsertNext p H lib post S base fs sp size g back vec out cap rows i bytes mine k
      u.mem) : Served p lib post u :=
  insertFill ses codeW code frame h work df enter fun _ _ _ filled =>
    insertRelease ses codeW code frame h work filled next

end BtcLean.Impl.ISA.X86.Interpreter
