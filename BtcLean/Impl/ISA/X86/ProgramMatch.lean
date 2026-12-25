import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.InterpreterReader
import BtcLean.Impl.ISA.X86.ProgramMatchCode
import BtcLean.Impl.ISA.X86.ScriptHashInput

/-!
  # IsWitnessProgram for a witness program on x86-64

  Checked claims:
  * If the reference finds a witness program, the function returns true. The
    version is stored, and the vector holds a new block with the program.
  * Nothing else in the memory of the caller changes.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs sp guard back script data new vec dst : Word} {r g : Nat → Word}
  {f : Flags} {code program : List UInt8} {mine : List (Word × Nat)} {n k version : Nat}
  {u : State} {post : State → Prop}

/-- The stack that a call uses. -/
def matchShape : FrameShape := ⟨4104, 80⟩

/-- What the function writes for its caller: the vector and the version. -/
def matchRest (vec dst : Word) : List (Word × Nat) := [(vec, 24), (dst, 4)]

/-- The state after a match. -/
structure ProgramMatched (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs sp vec dst back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (k version : Nat) (program : List UInt8) (new : Word) (v : State) :
    Prop where
  /-- The return. -/
  site : CallSite (sp + 80#64) fs g back v
  /-- The return value. -/
  value : v.regs 0 = 1
  /-- The version. -/
  version : readLE v.mem dst 4 = word version
  /-- The block is not null. -/
  nonzero : new ≠ 0
  /-- The start of the vector. -/
  first : readLE v.mem vec 8 = new
  /-- Its end. -/
  last : readLE v.mem (vec + 8#64) 8 = new + word program.length
  /-- The end of its storage. -/
  stop : readLE v.mem (vec + 16#64) 8 = new + word program.length
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage. -/
  work : HeapWork H S base v.mem ((new, program.length) :: mine) k
  /-- What has changed. -/
  trail : ∃ news, HeapTrail H (matchShape.range sp :: matchRest vec dst) start v.mem news ∧
    (new, program.length) ∈ news

/-- The parts of a witness program. -/
theorem program_parts (some : Script.witnessProgram? code = some (version, program)) :
    ∃ op size, code = op :: size :: program ∧ 4 ≤ code.length ∧ code.length ≤ 42 ∧
      IsVersion op.toBitVec ∧ opcodeVersion op.toBitVec = word version ∧
      size.toBitVec.toNat + 2 = code.length := by
  unfold Script.witnessProgram? at some
  split at some
  · rename_i op size rest
    split at some
    · rename_i good
      obtain ⟨large, small, kind, count⟩ := good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, rfl⟩ := some
      refine ⟨op, size, rfl, large, small, ?_, ?_, count⟩
      · rcases kind with rfl | range
        · exact .inl rfl
        · refine .inr ?_
          have value : op.toBitVec.toNat = op.toNat := rfl
          rw [BitVec.toNat_sub, value]
          change (2 ^ 8 - 81 + op.toNat) % 2 ^ 8 ≤ 15
          omega
      · by_cases zero : op = 0
        · subst zero
          rfl
        · have range := kind.resolve_left zero
          have other : op.toBitVec ≠ 0 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
          rw [opcodeVersion, ite_eq_right other, ite_eq_right zero]
          apply BitVec.eq_of_toNat_eq
          have value : op.toBitVec.toNat = op.toNat := rfl
          have small := op.toNat_lt
          rw [BitVec.toNat_sub, Counts.value (by omega)]
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
    · simp at some
  · simp at some

/-- The version is at most 16. -/
theorem version_small (some : Script.witnessProgram? code = some (version, program)) :
    version ≤ 16 := by
  unfold Script.witnessProgram? at some
  split at some
  · split at some
    · rename_i good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, -⟩ := some
      split
      · omega
      · have := good.2.2.1.resolve_left ‹_›
        omega
    · simp at some
  · simp at some

/-- The bounds of the script are known and the version is stored. -/
private def Headed (fs : Word) (r : Nat → Word) (m : Memory) (data dst : Word) (n version : Nat)
    (t : State) : Prop :=
  t.pc = programEntry + 229 ∧ t.fsBase = fs ∧ t.regs 3 = data ∧ t.regs 12 = data + word n ∧
    (∀ j ∈ [4, 5, 15], t.regs j = r j) ∧ t.mem = storeLE 4 m dst (word version)

/-- An inline script passes all tests. -/
private theorem headInline (linked : Linked p m) (len : r 2 = word code.length)
    (obj : r 7 = data) (same : r 0 = data) (into : r 6 = dst) (own : UserSpan p.writable dst 4)
    (at_ : ScriptAt p m data data code) (inline : code.length ≤ 28)
    (field : readLE m (data + 28#64) 4 = word code.length)
    (apart : Apart (dst, 4) (data, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 46, r, f, m, fs⟩
      (Headed fs r m data dst code.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨user, t, path, pcT, tlsT, r7, regs, memT⟩ := matchInline (f := f) (fs := fs) linked len
    obj same large inline at_.read (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT memT
  obtain ⟨-, v, path2, pcV, tlsV, regsV, memV⟩ := matchVersion (f := f') (fs := fs') linked
    ((regs 6 (by simp)).trans into) own
  have linked := linked.trace path2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV regsV
  obtain ⟨-, w, path3, pcW, tlsW, start, stop, regsW, memW⟩ := matchBounds (f := f2) (fs := fs2)
    (n := code.length) linked ((regs 0 (by simp)).trans same) inline
    (at_.objectRead.field 28 4 (by decide)) (by
      rw [memV, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  refine ⟨user, w, (path.trans path2).trans path3, pcW, tlsW, start, stop, fun j mem => ?_,
    memW.trans (memV.trans (by rw [r7, value]))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact (regsW _ (by simp)).trans (regs _ (by simp))

/-- So does a script behind a pointer. -/
private theorem headFar (linked : Linked p m) (len : r 2 = word (code.length + 29))
    (obj : r 7 = script) (same : r 0 = script) (into : r 6 = dst)
    (own : UserSpan p.writable dst 4) (at_ : ScriptAt p m script data code)
    (field : readLE m (script + 28#64) 4 = word (code.length + 29))
    (ptr : readLE m script 8 = data) (apart : Apart (dst, 4) (script, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 96, r, f, m, fs⟩
      (Headed fs r m data dst code.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨user, t, path, pcT, tlsT, r7, regs, memT⟩ := matchFar (f := f) (fs := fs) linked len
    obj ptr (at_.objectRead.head 8 (by decide)) large small at_.read
    (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT memT
  obtain ⟨-, v, path2, pcV, tlsV, regsV, memV⟩ := matchVersion (f := f') (fs := fs') linked
    ((regs 6 (by simp)).trans into) own
  have linked := linked.trace path2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV regsV
  obtain ⟨-, w, path3, pcW, tlsW, start, stop, regsW, memW⟩ := matchBoundsFar (f := f2)
    (fs := fs2) (n := code.length) (data := data) linked ((regs 0 (by simp)).trans same) small
    at_.objectRead (by
      rw [memV, ← ptr]
      exact storeLE_changes.read (.single (apart.mono_right (.head (by decide))).reads)) (by
      rw [memV, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  refine ⟨user, w, (path.trans path2).trans path3, pcW, tlsW, start, stop, fun j mem => ?_,
    memW.trans (memV.trans (by rw [r7, value]))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact (regsW _ (by simp)).trans (regs _ (by simp))

/-- The stack is large enough for storage calls. -/
theorem matchShape_usable : matchShape.Usable := ⟨by decide, by decide⟩

/-- The saved registers lie above the stack of the storage calls. -/
private theorem savedAbove : Clearance matchShape (programSaved guard back g) := by
  simp only [Clearance, programSaved, cellSlots, List.map_cons, List.map_nil]
  decide

/-- A call of IsWitnessProgram. -/
structure MatchEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs sp script data vec dst back : Word) (g : Nat → Word) (code : List UInt8)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The stack pointer. -/
  top : u.regs 4 = sp + 72#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = g j
  /-- The return address. -/
  link : readLE u.mem (sp + 72#64) 8 = back
  /-- The caller is a user program. -/
  user : back.toNat < 2 ^ 47
  /-- The first argument is the script. -/
  scriptArg : u.regs 7 = script
  /-- The second argument is the place for the version. -/
  versionArg : u.regs 6 = dst
  /-- The third argument is the vector. -/
  vectorArg : u.regs 2 = vec
  /-- The vector is empty. -/
  empty : readLE u.mem vec 8 = 0
  /-- The script is in use and does not overlap what the function changes. -/
  input : ScriptInput p H u.mem (matchShape.range sp :: matchRest vec dst) script data code
  /-- The vector is not at the place for the version. -/
  apart : Apart (vec, 24) (dst, 4)
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

/-- The frame itself without the stack below it. -/
private theorem bodyRoom (room : StackRoom p 4104 80 0 sp) : StackRoom p 0 80 0 sp := by
  have full : sp - BitVec.ofNat 64 4104 + BitVec.ofNat 64 4104 = sp := BitVec.sub_add_cancel _ _
  have read := room.read.field 4104 80 (by decide)
  have write := room.write.field 4104 80 (by decide)
  rw [full] at read write
  exact ⟨room.aligned, by simpa using read, by simpa using write⟩

/-- The function stores the version and knows the bounds of the script. -/
private theorem matchTests (fixed : FrameFixed p H lib S base fs matchShape sp (matchRest vec dst))
    (linked : Linked p base) (canary : readLE base (fs + 40#64) 8 = guard)
    (entry : MatchEntry p H S base fs sp script data vec dst back g code mine k u)
    (some : Script.witnessProgram? code = some (version, program)) :
    ∃ t, CheckedTrace p u t ∧ t.pc = programEntry + 229 ∧ t.fsBase = fs ∧ t.regs 3 = data ∧
      t.regs 12 = data + word code.length ∧ t.regs 4 = sp ∧ t.regs 5 = vec ∧ t.regs 15 = g 15 ∧
      FrameState H S base u.mem matchShape sp (matchRest vec dst) mine k t.mem
        (programSaved guard back g) [] ∧
      readLE t.mem dst 4 = word version ∧ readLE t.mem vec 8 = 0 := by
  have ses := fixed.ses
  have room := fixed.room
  have narrow := bodyRoom room
  have code' := linked.work ses entry.work
  have at_ := entry.input.script
  obtain ⟨-, -, -, large, small, -, -, -⟩ := program_parts some
  have whole : (matchShape.range sp) ∈ matchShape.range sp :: matchRest vec dst :=
    List.mem_cons_self
  have own : ∀ r ∈ [((sp, 80) : Word × Nat)], Part r (matchShape.range sp) :=
    List.forall_mem_singleton.mpr (by
      simpa [spots] using matchShape.slots (sp := sp) (os := [(0#64, 80)]) (by decide))
  have ownFrame := own _ (List.mem_singleton_self _)
  have sub : sp - BitVec.ofNat 64 0 = sp := BitVec.sub_zero _
  have frameInside : Part (sp, 80) S := ownFrame.trans fixed.frame.inside
  have gapGuard : Apart (sp, 80) (fs + 40#64, 8) := ses.away.mono frameInside
  have gapObject := (entry.input.objectClear _ whole).mono ownFrame
  have dstMem : (dst, 4) ∈ matchRest vec dst := by simp [matchRest]
  have vecMem : (vec, 24) ∈ matchRest vec dst := by simp [matchRest]
  have dstOwn : UserSpan p.writable dst 4 :=
    span_part ses.write (fixed.inside _ dstMem) (by norm_num)
  have state : FrameState H S base u.mem matchShape sp (matchRest vec dst) mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  have guard' := (ses.canary entry.work).trans canary
  have saved := calleeSaved_all.mp entry.saved
  obtain ⟨n, size, form⟩ : ∃ n, readLE u.mem (script + 28#64) 4 = word n ∧
      ((n = code.length ∧ code.length ≤ 28 ∧ script = data) ∨
        (n = code.length + 29 ∧ readLE u.mem script 8 = data)) := by
    rcases at_.object with ⟨size, inline, same⟩ | ⟨size, ptr⟩
    · exact ⟨_, size, .inl ⟨rfl, inline, same⟩⟩
    · exact ⟨_, size, .inr ⟨rfl, ptr⟩⟩
  have empty := entry.empty
  have apart := entry.apart
  have input := entry.input
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pc, top, tls, df, -, link, user, obj, into, vector, -, -, -, work⟩ := entry
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, len, objT, sameT, r15, r5, r6, keep, cells⟩ := programEnter
    (f := f) (fs := fsU) (n := n) code' narrow top obj ses.tls (by rw [sub]; exact gapGuard.reads)
    guard' link (at_.objectRead.field 28 4 (by decide)) (by
      rw [sub]
      exact gapObject.reads.field 28 4 (by norm_num)) size (by omega)
  have h1 := state.changes (rs := []) (os := [(0#64, 72)]) fixed keep (by simp) (by decide) cells
  obtain ⟨names, trail, -⟩ := h1.trail
  have atT := input.now trail
  have linkedT := linked.work ses h1.work
  have keepWide := frameSlots (n := 80) keep (by decide)
  have sizeT := (frameKeeps keepWide (n := 80) (a := script + 28#64) (k := 4)
    (gapObject.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp)))).trans size
  have emptyT : readLE t.mem vec 8 = 0 := (frameKeeps keepWide
    (((fixed.apart _ vecMem).mono ownFrame).mono_right (.head (by decide)))).trans empty
  have dstClear : Apart (dst, 4) (script, 32) :=
    input.objectClear _ (List.mem_cons_of_mem _ dstMem)
  obtain ⟨pcX, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT
  have finish (t : State) (path' : CheckedTrace p ⟨programEntry + (if 28 < n then 96 else 46), r',
      f', m', fs'⟩ t) (head : Headed fs' r' m' data dst code.length version t) :
      ∃ t, CheckedTrace p ⟨programEntry, r, f, m, fs'⟩ t ∧ t.pc = programEntry + 229 ∧
        t.fsBase = fs' ∧ t.regs 3 = data ∧ t.regs 12 = data + word code.length ∧ t.regs 4 = sp ∧
        t.regs 5 = vec ∧ t.regs 15 = g 15 ∧
        FrameState H S base m matchShape sp (matchRest vec dst) mine k t.mem
          (programSaved guard back g) [] ∧
        readLE t.mem dst 4 = word version ∧ readLE t.mem vec 8 = 0 := by
    obtain ⟨pcV, tlsV, start, stop, regs, memV⟩ := head
    have keepV : Changes ([(dst, 4)] ++ spots sp []) m' t.mem := memV ▸ storeLE_changes
    refine ⟨t, path.trans path', pcV, tlsV, start, stop, (regs 4 (by simp)).trans topT,
      ((regs 5 (by simp)).trans r5).trans vector,
      ((regs 15 (by simp)).trans r15).trans saved.2.2.2.2.2, ?_, ?_, ?_⟩
    · have same : programSaved guard back r = programSaved guard back g := by
        obtain ⟨s3, s5, s12, s13, s14, s15⟩ := saved
        simp only [programSaved, s3, s5, s12, s13, s14]
      rw [same] at h1
      exact h1.store fixed keepV (List.forall_mem_singleton.mpr
        ⟨(dst, 4), List.mem_append_left _ dstMem, .refl⟩) (by simp) (by simp) savedAbove.fits
    · rw [memV, StackReads.four]
      exact Counts.low (by have := version_small some; omega)
    · refine (keepV.read (.single ?_)).trans emptyT
      exact (apart.symm.mono_right (.head (by decide))).reads
  rcases form with ⟨rfl, inline, rfl⟩ | ⟨rfl, ptr⟩
  · rw [ite_eq_right (by omega)] at finish
    obtain ⟨-, w, path2, head⟩ := headInline (f := f') (fs := fs') linkedT len objT sameT
      (r6.trans into) dstOwn atT inline sizeT dstClear some
    exact finish w path2 head
  · rw [ite_eq_left (by omega)] at finish
    have ptrT := (frameKeeps keepWide (gapObject.mono_right (.head (by decide)))).trans ptr
    obtain ⟨-, w, path2, head⟩ := headFar (f := f') (fs := fs') linkedT len objT sameT
      (r6.trans into) dstOwn atT sizeT ptrT dstClear some
    exact finish w path2 head

/-- The block is there and holds the program. -/
private theorem matchBlock (fixed : FrameFixed p H lib S base fs matchShape sp [])
    (linked : Linked p base) (h : FrameState H S base start matchShape sp [] mine (k + 1) u.mem
      (programSaved guard back g) []) (input : ScriptInput p H start [matchShape.range sp] script
      data code)
    (some : Script.witnessProgram? code = some (version, program))
    (pc : u.pc = programEntry + 229) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (from_ : u.regs 3 = data) (stop : u.regs 12 = data + word code.length) (top : u.regs 4 = sp)
    (vector : u.regs 5 = vec) (s15 : u.regs 15 = g 15)
    (next : ∀ v new, v.pc = programEntry + 330 → v.fsBase = fs → v.directionFlag = false →
      v.regs 0 = new → v.regs 1 = word program.length → v.regs 13 = new + word program.length →
      v.regs 4 = sp → v.regs 5 = vec → v.regs 15 = g 15 → new ≠ 0 →
      ShaReply.argument v.mem new (word program.length) = program →
      FrameState H S base start matchShape sp [] mine k v.mem (programSaved guard back g)
        [(new, program.length)] → Served p lib post v) :
    Served p lib post u := by
  have ses := fixed.ses
  obtain ⟨op, size, shape, large, small, -, -, -⟩ := program_parts some
  have length : code.length = program.length + 2 := by simp [shape]
  have code0 := linked.work ses h.work
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, c, path, heap, call, count, r13, r14, regs, keep⟩ := matchAsk (f := f) (fs := fsU)
    (l := program.length) code0 fixed.room top from_ (by rw [stop, length]) (by omega) (by omega)
  have h1 := h.store (rs := []) (os := [(0#64, 24)]) fixed keep (by simp) (by decide) (by
    simp only [programSaved, cellSlots, List.map_cons, List.map_nil]
    decide) savedAbove.fits
  have dfC := path.direction.trans df
  refine .code path ((h1.call fixed savedAbove call).create fixed savedAbove call dfC (by decide)
    count (by omega) (by unfold heapLimit; omega) fun v site nonzero _ h2 => ?_)
  obtain ⟨names, trail, own⟩ := h2.trail
  have at_ := input.now trail
  have linkedV := linked.work ses h2.work
  have block := (h2.work.usable _ List.mem_cons_self).1
  have dataApart : Apart (v.regs 0, program.length) (data, code.length) :=
    trail.apart (own _ List.mem_cons_self) input.owned input.clear
  obtain ⟨v3, v5, v12, v13, v14, v15⟩ := calleeSaved_all.mp site.kept
  obtain ⟨pcV, topV, -, tlsV, dfV⟩ := site
  obtain ⟨pcX, r1, f1, m1, fs1⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨-, w, path2, pcW, tlsW, w1, w2, w13, regsW, memW⟩ := matchGranted (f := f1) (fs := fs1)
    (l := program.length) (new := r1 0) linkedV (v3.trans ((regs 3 (by simp)).trans from_)) rfl
    (v14.trans r14) (v12.trans ((regs 12 (by simp)).trans (by rw [stop, length])))
    (v13.trans r13) (by omega) (by omega)
  obtain ⟨pcX, r2, f2, m2, fs2⟩ := w
  dsimp only at *
  subst pcW tlsW memW
  have tail : Part (data + 2#64, program.length) (data, code.length) :=
    .at_ (s := (data, code.length)) 2#64 program.length (by
      change 2 + program.length ≤ code.length
      omega)
  obtain ⟨-, x, path3, pcX, tlsX, regsX, keepX, copied⟩ := matchCopy (f := f2) (fs := fs2)
    (data := data) (new := r1 0) linkedV
    ((regsW 3 (by simp)).trans (v3.trans ((regs 3 (by simp)).trans from_)))
    (regsW 0 (by simp)) w1 (by omega) w2 (by omega) (at_.read.field 2 program.length (by omega))
    ⟨block.1, fun i lt => ⟨(block.2 i lt).1, (block.2 i lt).2.2⟩⟩ (dataApart.mono_right tail)
  have h3 := h2.changes (rs := [(r1 0, program.length)]) (os := []) fixed keepX
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
    (by simp) (h2.kept (rs := [(r1 0, program.length)]) (os := []) fixed
      (h2.own (rs := [(r1 0, program.length)]) (os := []) fixed keepX
        (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
        (by simp)) (List.forall_mem_singleton.mpr
          ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩) (by simp) savedAbove.fits)
  have reg (j : Nat) (two : j ≠ 2) (six : j ≠ 6) := regsX j two six
  refine .code (path2.trans path3) (next x (r1 0) pcX tlsX
    (path3.direction.trans (path2.direction.trans dfV)) ((reg 0 (by decide) (by decide)).trans
      (regsW 0 (by simp))) ((reg 1 (by decide) (by decide)).trans w1)
    ((reg 13 (by decide) (by decide)).trans w13) ((reg 4 (by decide) (by decide)).trans
      ((regsW 4 (by simp)).trans topV)) ?_ ?_ nonzero ?_ h3)
  · exact (reg 5 (by decide) (by decide)).trans ((regsW 5 (by simp)).trans
      (v5.trans ((regs 5 (by simp)).trans vector)))
  · exact (reg 15 (by decide) (by decide)).trans ((regsW 15 (by simp)).trans
      (v15.trans ((regs 15 (by simp)).trans s15)))
  · refine Interpreter.slice_of_bytes (by omega) fun i lt => ?_
    rw [copied i lt]
    have byte := slice_byte at_.bytes (i := i + 2) (by omega)
    rw [show word (i + 2) = 2#64 + word i by
      rw [BitVec.add_comm]
      exact (Counts.add i 2).symm, ← BitVec.add_assoc] at byte
    rw [byte]
    simp [shape]

/-- Storing the header changes only the vector. -/
private theorem header_changes {l : Nat} : Changes [(vec, 24)] m (headerMemory m vec new l) := by
  have part (o : Word) (fit : o.toNat + 8 ≤ 24) (m : Memory) (v : Word) :
      Changes [(vec, 24)] m (storeLE 8 m (vec + o) v) :=
    storeLE_changes.parts fun _ mem => ⟨(vec, 24), List.mem_singleton_self _,
      List.mem_singleton.mp mem ▸ .at_ (s := (vec, 24)) o 8 fit⟩
  have first := part 0 (by decide) m new
  rw [show vec + 0 = vec from BitVec.add_zero _] at first
  exact (first.trans (part 8#64 (by decide) _ _)).trans (part 16#64 (by decide) _ _)

/-- If the script is a witness program, the function returns true, stores
the version and fills the vector with the program. -/
theorem programMatch (fixed : FrameFixed p H lib S base fs matchShape sp (matchRest vec dst))
    (linked : Linked p base) (canary : readLE base (fs + 40#64) 8 = guard)
    (entry : MatchEntry p H S base fs sp script data vec dst back g code mine (k + 1) u)
    (some : Script.witnessProgram? code = some (version, program))
    (next : ∀ v new, ProgramMatched p H S base u.mem fs sp vec dst back g mine k version program
      new v → Served p lib post v) :
    Served p lib post u := by
  have ses := fixed.ses
  have user := entry.user
  have input := entry.input
  have dstMem : (dst, 4) ∈ matchRest vec dst := by simp [matchRest]
  have vecMem : (vec, 24) ∈ matchRest vec dst := by simp [matchRest]
  have apart := entry.apart
  obtain ⟨t, path, pcT, tlsT, r3, r12, r4, r5, r15, h1, version', empty⟩ := matchTests fixed linked
    canary entry some
  have dfT := path.direction.trans entry.direction
  generalize u.mem = start at *
  have fixed' : FrameFixed p H lib S base fs matchShape sp [] :=
    { fixed with inside := by simp, apart := by simp }
  obtain ⟨names, trail, -⟩ := h1.trail
  refine .code path (matchBlock (start := t.mem) fixed' linked
    ⟨h1.cells, h1.work, [], .start, by simp⟩ (input.later trail fun q mem =>
      ⟨q, List.mem_append_left _ (List.mem_singleton.mp mem ▸ List.mem_cons_self), .refl⟩)
    some pcT tlsT dfT r3 r12 r4 r5 r15 fun v new pcV tlsV dfV v0 v1 v13 v4 v5 v15 nonzero bytes
      h2 => ?_)
  obtain ⟨more, trail2, own⟩ := h2.trail
  have onStack {r : Word × Nat} (mem : r ∈ matchRest vec dst) : H.Owned t.mem r.1 r.2 :=
    h1.work.owned ⟨S, List.mem_cons_self, fixed.inside r mem⟩
  have gap {r : Word × Nat} (mem : r ∈ matchRest vec dst) : Clear [matchShape.range sp] r.1 r.2 :=
    .single (fixed.apart r mem).reads
  have emptyV : readLE v.mem vec 8 = 0 := (trail2.keeps.read
    ((onStack (r := (vec, 24)) vecMem).head 8 (by norm_num))
    (.single ((fixed.apart _ vecMem).mono_right (.head (by norm_num))).reads)).trans empty
  have versionV : readLE v.mem dst 4 = word version :=
    (trail2.keeps.read (onStack dstMem) (gap dstMem)).trans version'
  have h3 : FrameState H S base start matchShape sp (matchRest vec dst) mine k v.mem
      (programSaved guard back g) [(new, program.length)] :=
    ⟨h2.cells, h2.work, _, trail.trans trail2 fun q mem => ⟨q, List.mem_append_left _
      (List.mem_singleton.mp mem ▸ List.mem_cons_self), .refl⟩,
      fun b mem => List.mem_append_left _ (own b mem)⟩
  have dfV' := dfV
  obtain ⟨pcX, r, f, m, fsX⟩ := v
  dsimp only at *
  subst pcV tlsV
  have vecInside := fixed.inside _ vecMem
  obtain ⟨-, w, path2, pcW, tlsW, w1, regsW, memW⟩ := matchStore (f := f) (fs := fsX)
    (l := program.length) (linked.work ses h2.work) v5 v0 v1 v13
    (span_part ses.write vecInside (by norm_num)) (span_part ses.read vecInside (by norm_num))
    emptyV
  have keep : Changes ([(vec, 24)] ++ spots sp []) m w.mem := memW ▸ header_changes
  have h4 := h3.store fixed keep (List.forall_mem_singleton.mpr
    ⟨(vec, 24), List.mem_append_left _ vecMem, .refl⟩) (by simp) (by simp) savedAbove.fits
  have keep : Changes [(vec, 24)] m w.mem := keep
  have room := fixed.room
  have narrow := bodyRoom room
  have blockApart : Apart (vec, 24) (new, program.length) :=
    h3.away vecInside _ (List.mem_singleton_self _)
  obtain ⟨names4, trail4, own4⟩ := h4.trail
  have linkedW := linked.work ses h4.work
  have guardW := (ses.canary h4.work).trans canary
  have dfW := path2.direction.trans dfV
  obtain ⟨pcX, r', f', m', fs'⟩ := w
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, x, path3, pcX, top, saved, tlsX, memX, result⟩ := programLeave (f := f') linkedW
    narrow ((regsW 4 (by simp)).trans v4) w1 (by decide) ((regsW 15 (by simp)).trans v15) ses.tls
    guardW h4.cells user
  have fields : readLE m' vec 8 = new ∧ readLE m' (vec + 8#64) 8 = new + word program.length ∧
      readLE m' (vec + 16#64) 8 = new + word program.length := by
    rw [memW, headerMemory]
    stack_reads
    simp
  subst memX
  have few : program.length < 2 ^ 64 := by
    obtain ⟨_, _, shape, -, small, -⟩ := program_parts some
    simp only [shape, List.length_cons] at small
    omega
  refine .code (path2.trans path3) (next x new ⟨⟨pcX, top, saved, tlsX,
    path3.direction.trans dfW⟩, result, ?_, nonzero, fields.1, fields.2.1, fields.2.2, ?_, h4.work,
    names4, trail4, own4 _ (List.mem_singleton_self _)⟩)
  · exact (keep.read (.single apart.reads)).trans versionV
  · refine (slice_congr few fun i lt => keep _ (outside_iff.mpr
      (List.forall_mem_singleton.mpr fun hit => blockApart _ hit (hits_offset lt)))).trans bytes

end BtcLean.Impl.ISA.X86.ScriptHash
