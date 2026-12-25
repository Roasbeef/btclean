import BtcLean.Impl.ISA.X86.InterpreterMultiCopyCode
import BtcLean.Impl.ISA.X86.InterpreterMultiMiddle

/-!
  # The copy of the script code for CHECKMULTISIG on x86-64

  Checked claims:
  * `copyPhase`: a script code of at most 28 bytes goes to the object in the
    frame, a longer one to a new block. The object then holds the bytes of
    the script after the last separator.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first : Memory} {fs old out nine : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k j n room outCap : Nat} {last : List UInt8}
  {rows : List StackRow} {q : Nat → Word} {u : State} {post : State → Prop}

/-- The bytes that are copied. -/
structure Source (p : Permissions) (H : Heap (Data p)) (first : Memory) (E : EvalCall) :
    Prop where
  /-- They end at the end of the script. -/
  stop : E.stop = E.codeStart + word E.scriptCode.length
  /-- They can be read. -/
  read : UserSpan p.readable E.codeStart E.scriptCode.length
  /-- They are in use. -/
  own : H.Owned first E.codeStart E.scriptCode.length
  /-- They are not in the frame. -/
  frame : Apart E.range (E.codeStart, E.scriptCode.length)
  /-- They are not the status word. -/
  err : Apart (E.err, 4) (E.codeStart, E.scriptCode.length)
  /-- Their values. -/
  bytes : ShaReply.argument first E.codeStart (word E.scriptCode.length) = E.scriptCode
  /-- Their number. -/
  small : E.scriptCode.length ≤ 10000

/-- The script holds the bytes. -/
theorem Phase.source
    (ph : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (within : E.separator ≤ E.code.length) : Source p H first E := by
  obtain ⟨own, data⟩ := ph.stage.scriptData ph.fixed
  have fits := ph.fixed.short ph.notTap
  have len : E.scriptCode.length = E.code.length - E.separator := List.length_drop
  have part : ISA.Part (E.codeStart, E.scriptCode.length) (E.data, E.code.length) := by
    refine ISA.Part.at_ (s := (E.data, E.code.length)) (word E.separator) _ ?_
    rw [Counts.value (by omega), len, Nat.add_sub_cancel' within]
  refine ⟨?_, span_part ph.fixed.read part (by dsimp only; omega), ?_,
    (ph.fixed.clear _ (by simp [EvalCall.ranges])).mono_right part,
    (ph.fixed.clear _ (by simp [EvalCall.ranges])).mono_right part, ?_, by omega⟩
  · rw [len, EvalCall.stop, EvalCall.codeStart, BitVec.add_assoc, Counts.add,
      Nat.add_sub_cancel' within]
  · rw [len]
    exact own.field E.separator (E.code.length - E.separator) (by omega)
  · rw [len]
    exact argument_drop within (by omega) data

/-- The handler gets its own copy of the script code. -/
theorem copyPhase
    (ph : Phase p H lib S base start fs E mine (k + 1) first n old room last out outCap rows)
    (within : E.separator ≤ E.code.length)
    (site : CallSite E.sp fs q (evalEntry + 15983) u) (mem : u.mem = first)
    (frame : q 5 = E.sp + 1840#64) (one : u.regs 1 = out)
    (eight : u.regs 8 = out + word (24 * rows.length)) (r9 : u.regs 9 = nine)
    (next : ∀ v d c x, CallSite E.sp fs (put q 3 x) (evalEntry + 16206) v → v.regs 1 = out →
      v.regs 8 = out + word (24 * rows.length) → v.regs 9 = nine →
      Middle H S first E false k d c E.scriptCode [] v.mem → Served p lib post v) :
    Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := fixed.frame.room ses (by decide)
  have source := ph.source within
  have small := source.small
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have work0 : HeapWork H S first first [] (k + 1) := .start ph.stage.work.stack ph.stage.work.room
  have linked := ph.linked work0
  have cells := ph.stage.cells
  have dataAt := cells (88#64, 8, E.codeStart) (by simp [EvalCall.cells])
  have stopAt := cells (144#64, 8, E.stop) (by simp [EvalCall.cells])
  have vecAt := cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  rw [source.stop] at stopAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  subst mem
  have kept' := calleeSaved_all.mp kept
  have bp := kept'.2.1.trans frame
  have value : (word E.scriptCode.length).toNat = E.scriptCode.length := Counts.value (by omega)
  by_cases short : E.scriptCode.length ≤ 28
  · obtain ⟨-, t, path, pc, tls, same, one', eight', keep, size, data⟩ := copyInline (f := f)
      (fs := fs0) linked room' bp dataAt stopAt vecAt readVec ph.stage.stack.first
      ph.stage.stack.last fixed.apart.reads one eight short source.read source.frame.reads
    refine .code path (next t (E.sp + 1024#64) 0 (t.regs 3) ⟨pc, (same 4 (by simp)).trans top,
      calleeSaved_all.mpr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, tls, path.direction.trans df⟩ one' eight'
      ((same 9 (by simp)).trans r9)
      ⟨(fixed.frame.changes work0 keep (by decide)).fewer, ?_, .inl ⟨short, rfl, rfl, ?_⟩, ?_⟩)
    · exact (same 5 (by simp)).trans kept'.2.1
    · exact (same 12 (by simp)).trans kept'.2.2.1
    · exact (same 13 (by simp)).trans kept'.2.2.2.1
    · exact (same 14 (by simp)).trans kept'.2.2.2.2.1
    · exact (same 15 (by simp)).trans kept'.2.2.2.2.2
    · refine Heap.Keeps.parts (.changes keep (fixed.frame.owned work0 (by decide)))
        (List.forall_mem_singleton.mpr ⟨(E.sp + 1024#64, 64), by simp [midRanges, midSlots, spots],
          .offsets (by decide)⟩)
    · rw [BitVec.add_assoc]
      exact size
    · exact data.trans source.bytes
  · obtain ⟨-, t, path, heap, call, dst, keep, s8, s16, s32⟩ := copyRequest (f := f) (fs := fs0)
      linked room' top bp dataAt stopAt (by omega) (by omega)
    have df1 := path.direction.trans df
    have link := call.changes
      (os := [(8, 16), (32, 8), (1024, 32), (18446744073709551608#64, 8)])
      (StackBlock.spots_cover keep (by decide)) (by decide)
    have work1 := fixed.frame.changes work0 link (by decide)
    have inside : ∀ r ∈ spots E.sp [((8 : Word), 16), (32, 8), (1024, 32),
        (18446744073709551608#64, 8)], ∃ q ∈ midRanges E false, ISA.Part r q := by
      refine List.forall_mem_map.mpr fun z mem => ?_
      obtain ⟨y, mem', le⟩ := (by decide : ∀ z ∈ [((8 : Word), 16), (32, 8), (1024, 32),
        (18446744073709551608#64, 8)], ∃ y ∈ midSlots false, (z.1 - y.1).toNat + z.2 ≤ y.2) z mem
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, mem', rfl⟩), .offsets le⟩
    have trail1 : HeapTrail H (midRanges E false) m0 t.mem [] :=
      HeapTrail.start.changes link (fixed.frame.owned work0 (by decide)) (by simpa using inside)
    have spill (o : Word) (sep : SlotsApart (18446744073709551608#64, 8) (o, 8)) :
        readLE t.mem (E.sp + o) 8 = readLE heap (E.sp + o) 8 := by
      rw [call.mem, linkSlot_eq]
      exact storeLE_changes.read (Clear.apart (r := (E.sp + o, 8))
        (List.forall_mem_singleton.mpr sep.spots))
    refine .code path (request ses fixed.frame (by decide) (by decide) call df1 (by decide) work1
      trail1 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩ dst (by omega)
      (by unfold heapLimit; omega) fun v site effect work2 trail2 => ?_)
    have linked2 := ph.linked work2
    have keeps2 := trail2.keeps
    obtain ⟨head, end_⟩ := ph.header keeps2
    have dataAt2 := ph.cell keeps2 (o := 88#64) (i := 8) (by decide)
      (by simp [EvalCall.cells] : (88#64, 8, E.codeStart) ∈ E.cells)
    have stopAt2 := ph.cell keeps2 (o := 144#64) (i := 8) (by decide)
      (by simp [EvalCall.cells] : (144#64, 8, E.stop) ∈ E.cells)
    have vecAt2 := ph.cell keeps2 (o := 160#64) (i := 8) (by decide)
      (by simp [EvalCall.cells] : (160#64, 8, E.vec) ∈ E.cells)
    rw [source.stop] at stopAt2
    have spill2 (o : Word) (sep : SlotsApart (18446744073709551608#64, 8) (o, 8))
        (sep2 : SlotsApart (18446744073709547512#64, 4096) (o, 8))
        (fit : (o + 65760#64).toNat + 8 ≤ 67616) :
        readLE v.mem (E.sp + o) 8 = readLE heap (E.sp + o) 8 :=
      (effect.keeps.read (work1.owned (r := (E.sp + o, 8)) ⟨S, List.mem_cons_self,
        fixed.frame.slot o 8 fit⟩) (Clear.apart (r := (E.sp + o, 8))
          (List.forall_mem_singleton.mpr sep2.spots))).trans (spill o sep)
    have s8 := (spill2 8#64 (by decide) (by decide) (by decide)).trans (s8.trans one)
    have s16 := (spill2 16#64 (by decide) (by decide) (by decide)).trans (s16.trans eight)
    have s32 := (spill2 32#64 (by decide) (by decide) (by decide)).trans (s32.trans r9)
    have usable := work2.usable _ List.mem_cons_self
    have write : UserSpan p.writable (v.regs 0) E.scriptCode.length :=
      ses.writable work2 (r := (v.regs 0, E.scriptCode.length)) ⟨_, by simp, .refl⟩
        (by dsimp only; omega)
    have away := work2.away _ List.mem_cons_self
    have clearSource : ∀ r ∈ midRanges E false, Apart r (E.codeStart, E.scriptCode.length) :=
      List.forall_mem_cons.mpr ⟨source.err, fun r mem =>
        source.frame.mono (E.slots midSlots_fit r mem)⟩
    have own2 : H.Owned v.mem E.codeStart E.scriptCode.length :=
      keeps2.owned source.own (Clear.apart (r := (E.codeStart, E.scriptCode.length)) clearSource)
    have data2 : ShaReply.argument v.mem E.codeStart (word E.scriptCode.length) = E.scriptCode :=
      (keeps2.argument (value.symm ▸ source.own) (value.symm ▸
        Clear.apart (r := (E.codeStart, E.scriptCode.length)) clearSource)).trans source.bytes
    have gap : Apart (v.regs 0, E.scriptCode.length) (E.codeStart, E.scriptCode.length) :=
      fun x hit hit' => work2.fresh _ List.mem_cons_self x hit
        (Heap.Owned.hit (r := (E.codeStart, E.scriptCode.length)) source.own hit')
    generalize heq : v.regs 0 = a at *
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    have kept2' := calleeSaved_all.mp kept2
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept2'
    obtain ⟨-, w, path2, pc, tls, same, nine2, one2, eight2, mid, keep2, size, ptr, cap_, copy⟩ :=
      copyResume (f := f2) (fs := fs2) linked2 room' (kept2'.2.1.trans bp) dataAt2 stopAt2 vecAt2
        readVec head end_ fixed.apart.reads s8 s16 s32 heq kept2'.1 effect.nonzero (by omega)
        (by omega) source.read write gap.reads (away.mono_right fixed.frame.inside).reads
        (away.mono_right fixed.inside).reads
    have fields : Apart (a, E.scriptCode.length) (E.sp + 1024#64, 32) :=
      away.mono_right (fixed.frame.slot _ _ (by decide))
    have work3 := fixed.frame.changes work2 keep2 (by decide)
    have inside3 : ∀ r ∈ [(a, E.scriptCode.length)], ∃ q ∈ S :: [(a, E.scriptCode.length)],
        ISA.Part r q := List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩
    have clearField (o : Nat) (i : Nat) (fit : o + i ≤ 32) :
        Clear [(a, E.scriptCode.length)] (E.sp + 1024#64 + BitVec.ofNat 64 o) i :=
      (Clear.apart (r := (E.sp + 1024#64, 32)) (List.forall_mem_singleton.mpr fields)).field o i fit
    have trail3 := (trail2.changes keep2 (fixed.frame.owned work2 (by decide))
      (List.forall_mem_singleton.mpr ⟨(E.sp + 1024#64, 64), by simp [midRanges, midSlots, spots],
        .offsets (by decide)⟩)).changes copy.changes (fun r mem => work3.owned (inside3 r mem))
          (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)
    have blocks : scriptBlocks a E.scriptCode.length = [(a, E.scriptCode.length)] :=
      ite_eq_right (by omega)
    refine .code path2 (next w a E.scriptCode.length (w.regs 3) ⟨pc, (same 4 (by simp)).trans top2,
      calleeSaved_all.mpr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, tls, path2.direction.trans df2⟩ one2 eight2
      nine2
      ⟨by rw [blocks]; exact work3.changes copy.changes inside3, trail3.keeps,
        .inr ⟨by omega, ⟨?_, ?_, ?_, le_rfl, by omega⟩⟩, ?_⟩)
    · exact ((same 5 (by simp)).trans kept2'.2.1).trans kept'.2.1
    · exact ((same 12 (by simp)).trans kept2'.2.2.1).trans kept'.2.2.1
    · exact ((same 13 (by simp)).trans kept2'.2.2.2.1).trans kept'.2.2.2.1
    · exact ((same 14 (by simp)).trans kept2'.2.2.2.2.1).trans kept'.2.2.2.2.1
    · exact ((same 15 (by simp)).trans kept2'.2.2.2.2.2).trans kept'.2.2.2.2.2
    · refine (copy.changes.read (clearField 28 4 (by decide))).trans ?_
      rw [BitVec.add_assoc]
      exact size
    · have := clearField 0 8 (by decide)
      rw [BitVec.add_zero] at this
      exact (copy.changes.read this).trans ptr
    · refine (copy.changes.read (clearField 8 4 (by decide))).trans ?_
      rw [BitVec.add_assoc]
      exact cap_
    · refine (copy.argument (by omega)).trans (Eq.trans ?_ data2)
      refine keep2.argument (value.symm ▸ Clear.apart (r := (E.codeStart, E.scriptCode.length)) ?_)
      exact List.forall_mem_singleton.mpr (source.frame.mono (E.slot _ _ (by decide)))

end BtcLean.Impl.ISA.X86.Interpreter.Multi
