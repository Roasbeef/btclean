import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.RV64.CoreEvalReader
import BtcLean.Impl.ISA.RV64.CoreExecuteCall
import BtcLean.Impl.ISA.RV64.CoreProgramMatchCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashInput

/-!
  # IsWitnessProgram for a witness program on RV64

  Checked claims:
  * If the reference finds a witness program, the function returns true. The
    version is stored, and the vector holds a new block with the program.
  * Nothing else in the memory of the caller changes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core (IsVersion opcodeVersion program_parts version_small)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSha (saved)
open CoreSpend hiding Linked
open CoreWitness (returnRegs)
open StackBlock (spots spots_cover)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {sp cell guard back script data new vec dst : Word}
  {r g : Nat → Word} {code program : List UInt8} {mine : List (Word × Nat)}
  {n k version : Nat} {u : State} {post : State → Prop}

/-- The stack that a call uses. -/
def matchShape : FrameShape := ⟨4096, 96⟩

/-- What the function writes for its caller: the vector and the version. -/
def matchRest (vec dst : Word) : List (Word × Nat) := [(vec, 24), (dst, 4)]

/-- The state after a match. -/
structure ProgramMatched (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (sp vec dst back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (k version : Nat) (program : List UInt8) (new : Word) (v : State) :
    Prop where
  /-- The return. -/
  site : CallSite (sp + 96#64) g back v
  /-- The return value. -/
  value : v.regs 10 = 1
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

/-- The bounds of the script are known and the version is stored. -/
private def Headed (g : Nat → Word) (sp cell vec : Word) (m : Memory) (data dst : Word)
    (l version : Nat) (t : State) : Prop :=
  t.pc = programEntry + 216 ∧ Regs (boundRegs g sp cell vec data l) t.regs ∧
    t.mem = storeLE 4 m dst (word version)

/-- An inline script passes all tests. -/
private theorem headInline (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (len : r 14 = word code.length)
    (obj : r 10 = data) (same : r 15 = data) (into : r 11 = dst)
    (own : DataAccess p.writable dst 4)
    (at_ : ScriptAt p m data data code) (inline : code.length ≤ 28)
    (field : readLE m (data + 28#64) 4 = word code.length)
    (apart : Apart (dst, 4) (data, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 42, r, m⟩
      (Headed g sp cell vec m data dst program.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have length : code.length = program.length + 2 := by simp [shape]
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨t, path, pcT, regsT, valueT, intoT, objT, memT⟩ := matchInline linked hold len
    obj same into large inline at_.read (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', m'⟩ := t
  dsimp only at *
  subst pcT memT
  obtain ⟨v, path2, pcV, regsV, memV⟩ := matchVersion linked intoT own
  have linked := linked.trace path2
  obtain ⟨pc, r2, m2⟩ := v
  dsimp only at *
  subst pcV regsV
  obtain ⟨w, path3, pcW, regsW, memW⟩ := matchBounds (l := program.length) linked regsT objT
    (by omega) (field_access at_.objectRead at_.even 28#64 4 (by decide) (by decide)) (by
      rw [memV, ← length, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  exact ⟨w, (path.trans path2).trans path3, pcW, regsW, memW.trans (memV.trans (by
    rw [valueT, value]))⟩

/-- So does a script behind a pointer. -/
private theorem headFar (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (len : r 14 = word (code.length + 29))
    (obj : r 10 = script) (same : r 15 = script) (into : r 11 = dst)
    (own : DataAccess p.writable dst 4) (at_ : ScriptAt p m script data code)
    (field : readLE m (script + 28#64) 4 = word (code.length + 29))
    (ptr : readLE m script 8 = data) (apart : Apart (dst, 4) (script, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 90, r, m⟩
      (Headed g sp cell vec m data dst program.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have length : code.length = program.length + 2 := by simp [shape]
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  have access := first_access at_.objectRead at_.even 8 (by decide) (by decide)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨t, path, pcT, regsT, valueT, intoT, objT, memT⟩ := matchFar linked hold len
    obj same into ptr access large small at_.read
    (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', m'⟩ := t
  dsimp only at *
  subst pcT memT
  obtain ⟨v, path2, pcV, regsV, memV⟩ := matchVersion linked intoT own
  have linked := linked.trace path2
  obtain ⟨pc, r2, m2⟩ := v
  dsimp only at *
  subst pcV regsV
  obtain ⟨w, path3, pcW, regsW, memW⟩ := matchBoundsFar (l := program.length) (data := data)
    linked regsT objT (by omega) access (by
      rw [memV, ← ptr]
      exact storeLE_changes.read (.single (apart.mono_right (.head (by decide))).reads))
    (field_access at_.objectRead at_.even 28#64 4 (by decide) (by decide)) (by
      rw [memV, ← length, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  exact ⟨w, (path.trans path2).trans path3, pcW, regsW, memW.trans (memV.trans (by
    rw [valueT, value]))⟩

/-- The saved registers lie above the stack of the storage calls. -/
private theorem savedAbove : Clearance matchShape (programSaved guard back g) := by
  simp only [Clearance, programSaved, cellSlots, List.map_cons, List.map_nil]
  decide

/-- A call of IsWitnessProgram. -/
structure MatchEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (sp script data vec dst back : Word) (g : Nat → Word) (code : List UInt8)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The stack pointer. -/
  top : u.regs 2 = sp + 96#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ saved, u.regs j = g j
  /-- The return address. -/
  link : u.regs 1 = back
  /-- It is even. -/
  even : back.toNat % 2 = 0
  /-- The first argument is the script. -/
  scriptArg : u.regs 10 = script
  /-- The second argument is the place for the version. -/
  versionArg : u.regs 11 = dst
  /-- The third argument is the vector. -/
  vectorArg : u.regs 12 = vec
  /-- The vector is empty. -/
  empty : readLE u.mem vec 8 = 0
  /-- It is aligned. -/
  aligned : vec.toNat % 8 = 0
  /-- So is the place for the version. -/
  place : dst.toNat % 4 = 0
  /-- The script is in use and does not overlap what the function changes. -/
  input : ScriptInput p H u.mem (matchShape.range sp :: matchRest vec dst) script data code
  /-- The vector is not at the place for the version. -/
  apart : Apart (vec, 24) (dst, 4)
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

/-- The frame itself without the stack below it. -/
private theorem bodyFrame (frame : StackFrame S 4096 96 sp) : StackFrame S 0 96 sp := by
  refine ⟨frame.aligned, .trans ?_ frame.inside⟩
  have := Part.at_ (s := (sp - BitVec.ofNat 64 4096, 4096 + 96)) (BitVec.ofNat 64 4096) 96
    (show (BitVec.ofNat 64 4096).toNat + 96 ≤ 4096 + 96 by decide)
  rw [BitVec.sub_add_cancel] at this
  simpa using this

/-- The function stores the version and knows the bounds of the script. -/
private theorem matchTests
    (fixed : FrameFixed p H lib S base cell matchShape sp (matchRest vec dst))
    (linked : Linked p base)
    (entry : MatchEntry p H S base sp script data vec dst back g code mine k u)
    (some : Script.witnessProgram? code = some (version, program)) :
    ∃ t, CheckedTrace p u t ∧ t.pc = programEntry + 216 ∧
      Regs (boundRegs g sp cell vec data program.length) t.regs ∧
      FrameState H S base u.mem matchShape sp (matchRest vec dst) mine k t.mem
        (programSaved (readLE base cell 8) back g) [] ∧
      readLE t.mem dst 4 = word version ∧ readLE t.mem vec 8 = 0 := by
  have ses := fixed.ses
  have body := bodyFrame fixed.frame
  have code' := linked.work ses entry.work
  have at_ := entry.input.script
  obtain ⟨-, -, -, large, small, -, -, -⟩ := program_parts some
  have whole : (matchShape.range sp) ∈ matchShape.range sp :: matchRest vec dst :=
    List.mem_cons_self
  have own : Part (sp, 96) (matchShape.range sp) := by
    simpa [spots] using matchShape.slots (sp := sp) (os := [(0#64, 96)]) (by decide)
  have gapObject := (entry.input.objectClear _ whole).mono own
  have dstMem : (dst, 4) ∈ matchRest vec dst := by simp [matchRest]
  have vecMem : (vec, 24) ∈ matchRest vec dst := by simp [matchRest]
  have dstOwn : DataAccess p.writable dst 4 :=
    ⟨entry.place, (ses.stack (fixed.inside _ dstMem)).2⟩
  have state : FrameState H S base u.mem matchShape sp (matchRest vec dst) mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  have seen := body.seen ses entry.work
  obtain ⟨n, size, form⟩ : ∃ n, readLE u.mem (script + 28#64) 4 = word n ∧
      ((n = code.length ∧ code.length ≤ 28 ∧ script = data) ∨
        (n = code.length + 29 ∧ readLE u.mem script 8 = data)) := by
    rcases at_.object with ⟨size, inline, same⟩ | ⟨size, ptr⟩
    · exact ⟨_, size, .inl ⟨rfl, inline, same⟩⟩
    · exact ⟨_, size, .inr ⟨rfl, ptr⟩⟩
  have empty := entry.empty
  have apart := entry.apart
  have input := entry.input
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, top, kept, link, even, obj, into, vector, -, -, -, -, -, work⟩ := entry
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, topT, len, objT, sameT, r8, r9, r11, rest, keep, cells⟩ := programEnter
    (n := n) code' (body.room ses) top obj link seen at_ gapObject size (by omega)
  have saved' : programSaved (readLE base cell 8) back r =
      programSaved (readLE base cell 8) back g := by
    simp only [programSaved]
    rw [kept 21 (by simp [saved]), kept 20 (by simp [saved]), kept 19 (by simp [saved]),
      kept 18 (by simp [saved]), kept 9 (by simp [saved]), kept 8 (by simp [saved])]
  rw [saved'] at cells
  have regsT : Regs (matchRegs g sp cell vec) t.regs := by
    have other (j : Nat) (mem : j ∈ programRest) (mem' : j ∈ saved) : t.regs j = g j :=
      (rest j mem).trans (kept j mem')
    simp only [Regs, matchRegs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨topT, r8, r9.trans vector, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact other _ (by simp [programRest]) (by simp [saved])
  have h1 := state.changes (rs := []) (os := [(24#64, 72)]) fixed keep (by simp) (by decide) cells
  obtain ⟨names, trail, -⟩ := h1.trail
  have atT := input.now trail
  have linkedT := linked.work ses h1.work
  have keepWide := frameSlots (n := 96)
    (spots_cover (qs := [(0#64, 96)]) keep (by decide)) (by decide)
  have sizeT := (frameKeeps keepWide (n := 96) (a := script + 28#64) (k := 4)
    (gapObject.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp)))).trans size
  have emptyT : readLE t.mem vec 8 = 0 := (frameKeeps keepWide
    (((fixed.apart _ vecMem).mono own).mono_right (.head (by decide)))).trans empty
  have dstClear : Apart (dst, 4) (script, 32) :=
    input.objectClear _ (List.mem_cons_of_mem _ dstMem)
  obtain ⟨pcX, r', m'⟩ := t
  dsimp only at *
  subst pcT
  have finish (t : State) (path' : CheckedTrace p ⟨programEntry + (if 28 < n then 90 else 42), r',
      m'⟩ t) (head : Headed g sp cell vec m' data dst program.length version t) :
      ∃ t, CheckedTrace p ⟨programEntry, r, m⟩ t ∧ t.pc = programEntry + 216 ∧
        Regs (boundRegs g sp cell vec data program.length) t.regs ∧
        FrameState H S base m matchShape sp (matchRest vec dst) mine k t.mem
          (programSaved (readLE base cell 8) back g) [] ∧
        readLE t.mem dst 4 = word version ∧ readLE t.mem vec 8 = 0 := by
    obtain ⟨pcV, regs, memV⟩ := head
    have keepV : Changes ([(dst, 4)] ++ spots sp []) m' t.mem := memV ▸ storeLE_changes
    refine ⟨t, path.trans path', pcV, regs, ?_, ?_, ?_⟩
    · exact h1.store fixed keepV (List.forall_mem_singleton.mpr
        ⟨(dst, 4), List.mem_append_left _ dstMem, .refl⟩) (by simp) (by simp) savedAbove.fits
    · rw [memV, X86.StackReads.four]
      exact X86.Counts.low (by have := version_small some; omega)
    · refine (keepV.read (.single ?_)).trans emptyT
      exact (apart.symm.mono_right (.head (by decide))).reads
  rcases form with ⟨rfl, inline, rfl⟩ | ⟨rfl, ptr⟩
  · rw [ite_eq_right (by omega)] at finish
    obtain ⟨w, path2, head⟩ := headInline linkedT regsT len objT sameT (r11.trans into) dstOwn atT
      inline sizeT dstClear some
    exact finish w path2 head
  · rw [ite_eq_left (by omega)] at finish
    have ptrT := (frameKeeps keepWide (gapObject.mono_right (.head (by decide)))).trans ptr
    obtain ⟨w, path2, head⟩ := headFar linkedT regsT len objT sameT (r11.trans into) dstOwn atT
      sizeT ptrT dstClear some
    exact finish w path2 head

/-- The registers around the request are kept by the storage call. -/
private theorem askOwn {l : Nat} : ∀ v ∈ askRegs g sp cell vec data l,
    v.1 ∈ saved ∨ v = (2, sp) := by
  simp [askRegs, boundRegs, matchRegs, saved]

/-- The block is there and holds the program. -/
private theorem matchBlock (fixed : FrameFixed p H lib S base cell matchShape sp [])
    (linked : Linked p base) (h : FrameState H S base start matchShape sp [] mine (k + 1) u.mem
      (programSaved guard back g) []) (input : ScriptInput p H start [matchShape.range sp] script
      data code)
    (some : Script.witnessProgram? code = some (version, program))
    (pc : u.pc = programEntry + 216)
    (hold : Regs (boundRegs g sp cell vec data program.length) u.regs)
    (next : ∀ v new, v.pc = programEntry + 280 →
      Regs (fillRegs g sp cell vec new program.length) v.regs → new ≠ 0 →
      ShaReply.argument v.mem new (word program.length) = program →
      FrameState H S base start matchShape sp [] mine k v.mem (programSaved guard back g)
        [(new, program.length)] → Served p lib post v) :
    Served p lib post u := by
  have ses := fixed.ses
  obtain ⟨op, size, shape, large, small, -, -, -⟩ := program_parts some
  have length : code.length = program.length + 2 := by simp [shape]
  have code0 := linked.work ses h.work
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨c, path, call, link, count, regs, keep⟩ := matchAsk
    (l := program.length) code0 fixed.room hold (by omega) (by omega)
  have h1 := h.store (rs := []) (os := [(0#64, 24)]) fixed keep (by simp) (by decide) (by
    simp only [programSaved, cellSlots, List.map_cons, List.map_nil]
    decide) savedAbove.fits
  refine .code path (h1.create fixed savedAbove (back := programEntry + 248)
    ⟨call, rfl, link, (matchRegs_all (headRegs (headRegs regs))).1, fun _ _ => rfl⟩ (by decide)
    count (by omega) (by unfold heapLimit; omega) fun v site nonzero _ _ h2 => ?_)
  obtain ⟨names, trail, own⟩ := h2.trail
  have at_ := input.now trail
  have linkedV := linked.work ses h2.work
  have block := (h2.work.usable _ List.mem_cons_self).1
  have dataApart : Apart (v.regs 10, program.length) (data, code.length) :=
    trail.apart (own _ List.mem_cons_self) input.owned input.clear
  have regsV := returnRegs regs site askOwn
  have pcV := site.pc
  obtain ⟨pcX, r1, m1⟩ := v
  dsimp only at *
  subst pcV
  obtain ⟨w, path2, pcW, regsW, w14, w15, memW⟩ := matchGranted linkedV regsV rfl (by omega)
    (by omega)
  obtain ⟨pcX, r2, m2⟩ := w
  dsimp only at *
  subst pcW memW
  have tail : Part (data + 2#64, program.length) (data, code.length) :=
    .at_ (s := (data, code.length)) 2#64 program.length (by
      change 2 + program.length ≤ code.length
      omega)
  obtain ⟨x, path3, pcX, regsX, copied⟩ := matchCopy linkedV regsW w14 w15 (by omega) (by omega)
    (at_.read.field 2 program.length (by omega))
    ⟨block.1, fun i lt => (block.2 i lt).2⟩ (dataApart.mono_right tail).reads
  have keepX : Changes ([(r1 10, program.length)] ++ spots sp []) m2 x.mem := copied.changes
  have h3 := h2.store fixed keepX (List.forall_mem_singleton.mpr
    ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩) (by simp) (by simp) savedAbove.fits
  refine .code (path2.trans path3) (next x (r1 10) pcX regsX nonzero ?_ h3)
  refine CoreEval.slice_of_bytes (by omega) fun i lt => ?_
  rw [copied.bytes i lt]
  have byte := slice_byte at_.bytes (i := i + 2) (by omega)
  rw [show word (i + 2) = 2#64 + word i by
    rw [BitVec.add_comm]
    exact (X86.Counts.add i 2).symm, ← BitVec.add_assoc] at byte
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
theorem programMatch (fixed : FrameFixed p H lib S base cell matchShape sp (matchRest vec dst))
    (linked : Linked p base)
    (entry : MatchEntry p H S base sp script data vec dst back g code mine (k + 1) u)
    (some : Script.witnessProgram? code = some (version, program))
    (next : ∀ v new, ProgramMatched p H S base u.mem sp vec dst back g mine k version program
      new v → Served p lib post v) :
    Served p lib post u := by
  have ses := fixed.ses
  have even := entry.even
  have aligned := entry.aligned
  have input := entry.input
  have dstMem : (dst, 4) ∈ matchRest vec dst := by simp [matchRest]
  have vecMem : (vec, 24) ∈ matchRest vec dst := by simp [matchRest]
  have apart := entry.apart
  obtain ⟨t, path, pcT, regsT, h1, version', empty⟩ := matchTests fixed linked entry some
  generalize u.mem = start at *
  have fixed' : FrameFixed p H lib S base cell matchShape sp [] :=
    { fixed with inside := by simp, apart := by simp }
  obtain ⟨names, trail, -⟩ := h1.trail
  refine .code path (matchBlock (start := t.mem) fixed' linked
    ⟨h1.cells, h1.work, [], .start, by simp⟩ (input.later trail fun q mem =>
      ⟨q, List.mem_append_left _ (List.mem_singleton.mp mem ▸ List.mem_cons_self), .refl⟩)
    some pcT regsT fun v new pcV regsV nonzero bytes h2 => ?_)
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
      (programSaved (readLE base cell 8) back g) [(new, program.length)] :=
    ⟨h2.cells, h2.work, _, trail.trans trail2 fun q mem => ⟨q, List.mem_append_left _
      (List.mem_singleton.mp mem ▸ List.mem_cons_self), .refl⟩,
      fun b mem => List.mem_append_left _ (own b mem)⟩
  obtain ⟨pcX, r, m⟩ := v
  dsimp only at *
  subst pcV
  have vecInside := fixed.inside _ vecMem
  obtain ⟨w, path2, pcW, w10, regsW, memW⟩ := matchStore (linked.work ses h2.work) regsV aligned
    (ses.stack vecInside).1 (ses.stack vecInside).2 emptyV
  have keep : Changes ([(vec, 24)] ++ spots sp []) m w.mem := memW ▸ header_changes
  have h4 := h3.store fixed keep (List.forall_mem_singleton.mpr
    ⟨(vec, 24), List.mem_append_left _ vecMem, .refl⟩) (by simp) (by simp) savedAbove.fits
  have keep : Changes [(vec, 24)] m w.mem := keep
  have body := bodyFrame fixed.frame
  have blockApart : Apart (vec, 24) (new, program.length) :=
    h3.away vecInside _ (List.mem_singleton_self _)
  obtain ⟨names4, trail4, own4⟩ := h4.trail
  have linkedW := linked.work ses h4.work
  have seenW := body.seen ses h4.work
  obtain ⟨pcX, r', m'⟩ := w
  dsimp only at *
  subst pcW
  obtain ⟨w2, w8, -⟩ := matchRegs_all (headRegs regsW)
  obtain ⟨x, path3, site, result, memX⟩ := programLeave linkedW (body.room ses) w2 w8 seenW
    h4.cells even fun j mem => (headRegs regsW) (j, g j) (by
      simp only [programOwn, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [matchRegs])
  have fields : readLE m' vec 8 = new ∧ readLE m' (vec + 8#64) 8 = new + word program.length ∧
      readLE m' (vec + 16#64) 8 = new + word program.length := by
    rw [memW, headerMemory]
    rv_norm [and_self]
  obtain ⟨pcX, r3, m3⟩ := x
  dsimp only at *
  subst memX
  have few : program.length < 2 ^ 64 := by
    obtain ⟨_, _, shape, -, small, -⟩ := program_parts some
    simp only [shape, List.length_cons] at small
    omega
  refine .code (path2.trans path3) (next _ new ⟨site, result.trans w10, ?_, nonzero, fields.1,
    fields.2.1, fields.2.2, ?_, h4.work, names4, trail4, own4 _ (List.mem_singleton_self _)⟩)
  · exact (keep.read (.single apart.reads)).trans versionV
  · refine (slice_congr few fun i lt => keep _ (outside_iff.mpr
      (List.forall_mem_singleton.mpr fun hit => blockApart _ hit (hits_offset lt)))).trans bytes

end BtcLean.Impl.ISA.RV64.CoreScriptHash
