import BtcLean.Impl.ISA.X86.InterpreterInserted
import BtcLean.Impl.ISA.X86.InterpreterMiddleCopy
import BtcLean.Impl.ISA.X86.InterpreterMiddleItem
import BtcLean.Impl.ISA.X86.InterpreterMiddleMove

/-!
  # The function that inserts into a full stack on x86-64

  Checked claims:
  * `middleCode`: the function has all parts of an insertion at any place.
  * `Loaded.middle`: a call with a vector of a handler puts a copy of the
    vector at that place of the full stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp vec out item ptr guard back array place : Word}
  {vals : List (Word × Word)} {os : List (Word × Nat)} {i n len : Nat} {r g : Nat → Word}
  {f : Flags}

/-- The addresses, registers and spilled words of the function. -/
def middlePlan (out vec item guard back : Word) (g : Nat → Word) (i n len : Nat) : InsertPlan where
  outerBack := growEntry + 540
  itemBack := growEntry + 206
  copyBack := growEntry + 272
  filled := growEntry + 280
  freed := growEntry + 433
  sizeAt := 2
  outerRegs := middle out vec (word (24 * i)) (g 15) i n
  itemRegs array := middle out vec (array + word (24 * i)) array i n
  copyRegs array := middle out vec (array + word (24 * i)) array i n
  filledRegs array := middle out vec (array + word (24 * i)) array i n
  freedRegs array := middleFreed out vec array i n
  outerVals := middleSaved g guard back item n
  itemVals := (24#64, word len) :: middleSaved g guard back item n
  copyVals := (8#64, word len) :: (16#64, word (grown n)) :: growSaved g guard back
  filledVals := (16#64, word (grown n)) :: growSaved g guard back

/-- Spilled words survive changes to the new header and to other slots. -/
theorem Slots.aside (saved : Slots m sp vals) (keep : Changes ((place, 24) :: spots sp os) m heap)
    (away : Apart (growRange sp) (place, 24))
    (gap : ∀ v ∈ vals, (v.1 + 4104#64).toNat + 8 ≤ 4216 ∧ ∀ o ∈ os, SlotsApart o (v.1, 8)) :
    Slots heap sp vals := fun v mem =>
  (keep.read (Clear.apart (r := (sp + v.1, 8)) (List.forall_mem_cons.mpr
    ⟨(away.mono (growRange_slot _ _ (gap v mem).1)).symm, fun r mem' => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem'
      exact ((gap v mem).2 o own).spots⟩))).trans (saved v mem)

/-- The code stores the new header of the stack. -/
theorem middleInstall (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = middleFreed out vec array i n j)
    (size : readLE m (sp + 16#64) 8 = word len) (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨growEntry + 433, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 458 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧ Changes [(vec, 24)] m t.mem ∧
      readLE t.mem vec 8 = array ∧ readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * len)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have w0 : UserSpan p.writable vec 8 := by simpa using write.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (vec + 16#64) 8 := write.field 16 8 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨-, -, -, r13, r14, r15⟩ := kept
  simp only [middleFreed] at r13 r14 r15
  x86_steps 3 linked ex room [top, size, r13, r14, r15] 458
  have times : (word len + word len <<< 1) <<< 3 = word (24 * len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [times]
  refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl, ?_, ?_, ?_, ?_⟩
  · exact StackReads.field (StackReads.field (StackReads.fieldTop .refl (by decide)) _ (by decide))
      _ (by decide)
  all_goals stack_reads

/-- Changes to slots of the frame are changes of the frame. -/
theorem frame_parts (keep : Changes ((place, 24) :: spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 8#64).toNat + o.2 ≤ 112) :
    Changes [(place, 24), insertFrame sp] m heap := by
  refine keep.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, fun r mem => ?_⟩)
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  refine ⟨insertFrame sp, by simp, ?_⟩
  have := Part.at_ (s := insertFrame sp) (o.1 + 8#64) o.2 (fit o own)
  rwa [show (insertFrame sp).1 + (o.1 + 8#64) = sp + o.1 by
    change sp + 18446744073709551608#64 + (o.1 + 8#64) = sp + o.1
    rw [BitVec.add_comm o.1, ← BitVec.add_assoc, BitVec.add_assoc sp]
    exact congrArg (· + o.1) (BitVec.add_zero sp)] at this

/-- The function has all parts of an insertion. -/
theorem middleCode (ses : Session p H lib S base fs) (frame : StackFrame S 4104 112 sp)
    (inside : Part (vec, 24) S) (le : i ≤ n) (small : n ≤ 4000256) (short : len ≤ 520)
    (user : back.toNat < 2 ^ 47) :
    InsertCode p (Linked p) (middlePlan out vec item guard back g i n len) fs sp vec out item ptr
      guard back g 112 i n len := by
  have room := frame.room ses (by decide)
  have outerGap : ∀ v ∈ middleSaved g guard back item n, (v.1 + 4104#64).toNat + 8 ≤ 4216 ∧
      ∀ o ∈ [((18446744073709551608#64 : Word), 8), (24#64, 8)], SlotsApart o (v.1, 8) := by
    simp only [middleSaved, growSaved, List.forall_mem_cons]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by simp⟩
  have itemGap : ∀ v ∈ (16#64, word (grown n)) :: growSaved g guard back,
      (v.1 + 4104#64).toNat + 8 ≤ 4216 ∧
      ∀ o ∈ [((18446744073709551608#64 : Word), 8), (8#64, 8)], SlotsApart o (v.1, 8) := by
    simp only [growSaved, List.forall_mem_cons]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by simp⟩
  constructor
  case fits =>
    simp only [middlePlan, middleSaved, growSaved, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    decide
  case user =>
    exact ⟨by dsimp only [middlePlan]; decide, by dsimp only [middlePlan]; decide,
      by dsimp only [middlePlan]; decide, by dsimp only [middlePlan]; decide, user⟩
  case request =>
    intro m r f array linked top kept block saved write away access gap first last
    obtain ⟨valid, t, path, heap, keep, rest⟩ := middleItem (f := f) (fs := fs) linked room top kept
      block (BitVec.add_comm _ _) (saved (8#64, item) (by simp [middlePlan, middleSaved])) write
      away.reads access (gap.mono_right (Part.head (by decide))).reads first last short
    have savedT : Slots t.mem sp (middleSaved g guard back item n) :=
      Slots.aside saved keep away outerGap
    refine ⟨valid, t, path, heap, frame_parts keep (by decide), ?_⟩
    by_cases none : len = 0
    · rw [ite_eq_left none] at rest ⊢
      obtain ⟨pcT, topT, tlsT, keptT, r1, r2, f0, f16⟩ := rest
      exact ⟨⟨pcT, topT, tlsT, keptT, r1, r2⟩,
        fun v mem => savedT v (List.mem_cons_of_mem _ mem), f0, f16⟩
    · rw [ite_eq_right none] at rest ⊢
      exact ⟨rest.1, rest.2.1, List.forall_mem_cons.mpr ⟨rest.2.2, savedT⟩⟩
  case copy =>
    intro m r f array a linked top kept block saved write away access first last pos from_ into
    obtain ⟨valid, t, path, heap, keep, f0, f16, rest⟩ := middlePlace (f := f) (fs := fs) linked
      room top kept block (saved (8#64, item) (by simp [middlePlan, middleSaved]))
      (saved (24#64, word len) (by simp [middlePlan])) write away.reads access first last pos short
      from_ into
    have savedT : Slots heap sp ((16#64, word (grown n)) :: growSaved g guard back) :=
      Slots.aside (fun v mem => saved v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) keep
        away itemGap
    refine ⟨valid, t, path, heap, frame_parts keep (by decide), f0, f16, ?_⟩
    by_cases one : len = 1
    · rw [ite_eq_left one] at rest ⊢
      obtain ⟨pcT, topT, tlsT, keptT, r1, r2, mem⟩ := rest
      exact ⟨⟨pcT, topT, tlsT, keptT, r1, r2⟩, savedT, mem⟩
    · rw [ite_eq_right one] at rest ⊢
      obtain ⟨call, r7, r6, r2, spill⟩ := rest
      exact ⟨call, r7, r6, r2, List.forall_mem_cons.mpr ⟨spill, savedT⟩⟩
  case copied =>
    intro m r f array a linked top kept block saved
    obtain ⟨valid, t, path, pcT, topT, tlsT, keptT, r1, r2, mem⟩ := middleCopied (f := f) (fs := fs)
      linked room top kept block (saved (8#64, word len) (by simp [middlePlan]))
    exact ⟨valid, t, path, ⟨pcT, topT, tlsT, keptT, r1, r2⟩, mem,
      fun v own => saved v (List.mem_cons_of_mem _ own)⟩
  case move =>
    intro m r f array a linked site write fill read apart null access gap stop
    obtain ⟨-, top, -, kept, block, size⟩ := site
    exact middleMove linked room top kept block size le write fill read apart small null access gap
      stop
  case leave =>
    intro m r f array linked top kept saved canary write apart
    refine CheckedArrives.andThen (middleInstall (f := f) (fs := fs) linked room top kept
      (saved (16#64, word (grown n)) (by simp [middlePlan])) write) ?_
    rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, top1, tlsE, keep, first, last, stop⟩
    dsimp only at pcE top1 tlsE keep first last stop
    subst pcE tlsE
    have guardAt : readLE m1 (fs1 + 40#64) 8 = guard :=
      (keep.read (Clear.apart (r := (fs1 + 40#64, 8)) (List.forall_mem_singleton.mpr
        (ses.away.mono inside)))).trans canary
    have saved1 : Slots m1 sp (growSaved g guard back) := by
      refine Slots.changes (lo := 0#64) (n := 112) (fun v mem => saved v
        (List.mem_cons_of_mem _ mem)) keep (Clear.apart (r := (sp + 0#64, 112))
        (List.forall_mem_singleton.mpr (apart.mono (growRange_slot _ _ (by decide))).symm)) ?_
      simp only [growSaved, List.forall_mem_cons]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by simp⟩
    obtain ⟨valid, t, path, pcT, topT, keptT, tlsT, memT⟩ := growLeave (f := f1)
      (linked.trace path1) room top1 ses.tls guardAt saved1 user
    exact ⟨valid, t, path, pcT, topT, keptT, tlsT, memT ▸ keep, memT ▸ first, memT ▸ last,
      memT ▸ stop⟩

variable {start m0 : Memory} {old t slot : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n' room cap : Nat} {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}
  {u : State} {post : State → Prop}

/-- A call puts a copy of one of the vectors at place `i` of a full stack. -/
theorem Loaded.middle (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n' old room
      last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (call : Calling E.sp fs g m0 growEntry back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec)
    (pos : u.regs 6 = out + word (24 * i)) (src : u.regs 2 = E.sp + slot)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) (le : i ≤ rows.length)
    (next : ∀ v out' cap' a, CallSite E.sp fs g back v →
      Loaded H S base start E mine k v.mem n' old room last out' cap'
        (insertRow rows i ⟨a, bytes.length, bytes⟩) vs [] → Served p lib post v) :
    Served p lib post u := by
  have free : InsertRoom 18446744073709551504#64 112 := by decide
  have eq : E.sp = E.sp + 18446744073709551504#64 + 112#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have low := E.slots free.2.2.2.1
  rw [insertSlots_spots] at low
  have frameLow := low _ (List.mem_singleton_self _)
  have frame : StackFrame S 4104 112 (E.sp + 18446744073709551504#64) :=
    fixed.frame.callee eq (by decide) (by decide) (by decide)
  have code := middleCode (out := out) (item := E.sp + slot) (ptr := t) (guard := E.guard)
    (g := g) (len := bytes.length) fixed.ses frame fixed.inside le few short user
  refine h.insert fixed mem short free (fun work => fixed.linked.work fixed.ses work) code df full
    few le ?_ next
  have link := call.link
  have top := call.top
  have linked := fixed.linked.work fixed.ses h.stage.work
  have canary := (fixed.ses.canary h.stage.work).trans fixed.guard
  have first := h.stage.stack.first
  have last := h.stage.stack.last
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have lower : E.sp - 8 = E.sp + 18446744073709551504#64 + 104#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [lower] at top
  rw [top] at link
  obtain ⟨pcU, r, f, mU, fsU⟩ := u
  obtain ⟨pc, tls, -, -, kept⟩ := call
  dsimp only at *
  subst pc tls
  rw [show growEntry = growEntry + 0 from (BitVec.add_zero _).symm]
  obtain ⟨valid, t, path, done⟩ := middleEnter (f := f) linked
    (frame.room fixed.ses (by decide)) top kept fixed.ses.tls (frame.guard fixed.ses) canary link
    dst pos src (by simpa using read.field 0 16 (by decide))
    (by simpa using ((fixed.apart.mono frameLow).mono_right (Part.head (k := 16)
      (by decide))).reads) first last few
  exact ⟨valid, t, path, done⟩

end BtcLean.Impl.ISA.X86.Interpreter
