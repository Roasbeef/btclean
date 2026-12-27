import BtcLean.Impl.ISA.X86.InterpreterAppendCopy
import BtcLean.Impl.ISA.X86.InterpreterAppendItem
import BtcLean.Impl.ISA.X86.InterpreterAppendMove
import BtcLean.Impl.ISA.X86.InterpreterMiddleCode

/-!
  # A push onto a full stack as an insertion at its end on x86-64

  Checked claims:
  * `appendCode`: the push function has all parts of an insertion at the end.
  * `Loaded.append`: a call with a vector of a handler puts a copy of the
    vector on top of a full stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp vec out item ptr guard back array high : Word} {n len : Nat}
  {r g : Nat → Word} {f : Flags}

/-- The addresses, registers and spilled words of the push function. -/
def appendPlan (out vec item guard back : Word) (g : Nat → Word) (n len : Nat) : InsertPlan where
  outerBack := coreAMD64StackPushBase + 563
  itemBack := coreAMD64StackPushBase + 350
  copyBack := coreAMD64StackPushBase + 412
  filled := coreAMD64StackPushBase + 415
  freed := coreAMD64StackPushBase + 509
  sizeAt := 12
  outerRegs := append out vec item (word (24 * n)) (g 15) n
  itemRegs array := append out vec item (array + word (24 * n)) array n
  copyRegs array := append out vec (word len) (array + word (24 * n)) array n
  filledRegs array := append out vec (word len) (array + word (24 * n)) array n
  freedRegs array := appendFreed out vec array n len
  outerVals := (0#64, word (grown n)) :: appendSaved g guard back
  itemVals := (8#64, word len) :: (0#64, word (grown n)) :: appendSaved g guard back
  copyVals := (0#64, word (grown n)) :: appendSaved g guard back
  filledVals := (0#64, word (grown n)) :: appendSaved g guard back

/-- The code stores the new header of the stack. -/
theorem appendInstall (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j = appendFreed out vec array n len j)
    (size : readLE m sp 8 = word (grown n)) (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 509, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 162 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have w0 : UserSpan p.writable vec 8 := by simpa using write.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (vec + 16#64) 8 := write.field 16 8 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, -, -, -, r15⟩ := kept
  simp only [appendFreed, append, put_apply, Nat.reduceEqDiff, ↓reduceIte] at r3 r5 r15
  x86_steps 4 linked ex room [top, size, r3, r5, r15] 162
  have times : (word (grown n) + word (grown n) <<< 1) <<< 3 = word (24 * grown n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [times]
  refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl, ?_, ?_, ?_, ?_⟩
  · exact StackReads.field (StackReads.field (StackReads.fieldTop .refl (by decide)) _ (by decide))
      _ (by decide)
  all_goals stack_reads

/-- The saved words, seen from the caller's stack pointer. -/
theorem append_saved (at_ : sp = high + 18446744073709551520#64)
    (saved : Slots m sp (appendSaved g guard back)) : Slots m high (pushSaved g guard back) := by
  subst at_
  simp only [Slots, appendSaved, pushSaved, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, BitVec.add_assoc, BitVec.reduceAdd] at saved ⊢
  exact saved

/-- The push function has all parts of an insertion at the end. -/
theorem appendCode (ses : Session p H lib S base fs) (frame : StackFrame S 4104 112 sp)
    (outer : StackFrame S 65760 1856 high) (at_ : sp = high + 18446744073709551520#64)
    (inside : Part (vec, 24) S) (small : n ≤ 4000256) (short : len ≤ 520)
    (user : back.toNat < 2 ^ 47) :
    InsertCode p (StackHelpers p) (appendPlan out vec item guard back g n len) fs sp vec out item
      ptr guard back g 96 n n len := by
  have room := frame.room ses (by decide)
  have gaps : ∀ v ∈ (0#64, word (grown n)) :: appendSaved g guard back,
      (v.1 + 4104#64).toNat + 8 ≤ 4216 ∧
      ∀ o ∈ [((18446744073709551608#64 : Word), 8), (8#64, 8)], SlotsApart o (v.1, 8) := by
    simp only [appendSaved, List.forall_mem_cons]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by simp⟩
  constructor
  case fits =>
    simp only [appendPlan, appendSaved, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    decide
  case user =>
    exact ⟨by dsimp only [appendPlan]; decide, by dsimp only [appendPlan]; decide,
      by dsimp only [appendPlan]; decide, by dsimp only [appendPlan]; decide, user⟩
  case request =>
    intro m r f array linked top kept block saved write away access gap first last
    obtain ⟨valid, t, path, heap, keep, rest⟩ := appendItem (f := f) (fs := fs) linked room top kept
      block rfl write away.symm.reads access (gap.mono_right (Part.head (by decide))).reads first
      last short
    have savedT : Slots t.mem sp ((0#64, word (grown n)) :: appendSaved g guard back) :=
      Slots.aside saved keep away gaps
    refine ⟨valid, t, path, heap, frame_parts keep (by decide), ?_⟩
    by_cases none : len = 0
    · rw [ite_eq_left none] at rest ⊢
      obtain ⟨pcT, topT, tlsT, keptT, r1, f0, f16⟩ := rest
      have size : t.regs 12 = 0 := by
        rw [keptT 12 (by decide), none]
        rfl
      exact ⟨⟨pcT, topT, tlsT, keptT, r1, size⟩, savedT, f0, f16⟩
    · rw [ite_eq_right none] at rest ⊢
      exact ⟨rest.1, rest.2.1, List.forall_mem_cons.mpr ⟨rest.2.2, savedT⟩⟩
  case copy =>
    intro m r f array a linked top kept block saved write away access first last pos from_ into
    obtain ⟨valid, t, path, heap, keep, f0, f16, rest⟩ := appendPlace (f := f) (fs := fs) linked
      room top kept block (saved (8#64, word len) (by simp [appendPlan])) write access first last
      pos short from_ into
    have savedT : Slots heap sp ((0#64, word (grown n)) :: appendSaved g guard back) :=
      Slots.aside (fun v mem => saved v (List.mem_cons_of_mem _ mem)) keep away
        fun v mem => ⟨(gaps v mem).1, fun o own => (gaps v mem).2 o
          (List.mem_cons.mpr (.inl (List.mem_singleton.mp own)))⟩
    refine ⟨valid, t, path, heap, frame_parts keep (by decide), f0, f16, ?_⟩
    by_cases one : len = 1
    · rw [ite_eq_left one] at rest ⊢
      obtain ⟨pcT, topT, tlsT, keptT, r1, mem⟩ := rest
      exact ⟨⟨pcT, topT, tlsT, keptT, r1, keptT 12 (by decide)⟩, savedT, mem⟩
    · rw [ite_eq_right one] at rest ⊢
      obtain ⟨call, r7, r6, r2⟩ := rest
      exact ⟨call, r7, r6, r2, savedT⟩
  case copied =>
    intro m r f array a linked top kept block saved
    obtain ⟨valid, t, path, pcT, topT, tlsT, keptT, r1, mem⟩ := appendCopied (f := f) (fs := fs)
      linked top kept block
    exact ⟨valid, t, path, ⟨pcT, topT, tlsT, keptT, r1, keptT 12 (by decide)⟩, mem, saved⟩
  case move =>
    intro m r f array a linked site write fill read apart null access gap stop
    obtain ⟨-, top, -, kept, block, -⟩ := site
    exact appendMove linked room top kept block write fill read apart small null access gap stop
  case leave =>
    intro m r f array linked top kept saved canary write apart
    refine CheckedArrives.andThen (appendInstall (f := f) (fs := fs) linked room top kept
      (by simpa using saved (0#64, word (grown n)) (by simp [appendPlan])) write) ?_
    rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, top1, tlsE, keep, first, last, stop⟩
    dsimp only at pcE top1 tlsE keep first last stop
    subst pcE tlsE
    have guardAt : readLE m1 (fs1 + 40#64) 8 = guard :=
      (keep.read (Clear.apart (r := (fs1 + 40#64, 8)) (List.forall_mem_singleton.mpr
        (ses.away.mono inside)))).trans canary
    have saved1 : Slots m1 sp (appendSaved g guard back) := by
      refine Slots.changes (lo := 0#64) (n := 112) (fun v mem => saved v
        (List.mem_cons_of_mem _ mem)) keep (Clear.apart (r := (sp + 0#64, 112))
        (List.forall_mem_singleton.mpr (apart.mono (growRange_slot _ _ (by decide))).symm)) ?_
      simp only [appendSaved, List.forall_mem_cons]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by simp⟩
    obtain ⟨valid, t, path, pcT, topT, keptT, tlsT, memT⟩ := helperLeave (f := f1)
      (linked.trace path1) (outer.room ses (by decide)) (at_ ▸ top1) user guardAt ses.tls
      (append_saved at_ saved1)
    refine ⟨valid, t, path, pcT, topT.trans ?_, keptT, tlsT, memT ▸ keep, memT ▸ first,
      memT ▸ last, memT ▸ stop⟩
    rw [at_, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm

variable {start m0 : Memory} {old t slot : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n' room cap : Nat} {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}
  {u : State} {post : State → Prop}

/-- A call puts a copy of one of the vectors on top of a full stack. -/
theorem Loaded.append (helpers : StackHelpers p base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n' old room
      last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (call : Calling E.sp fs g m0 coreAMD64StackPushBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec) (src : u.regs 6 = E.sp + slot)
    (full : rows.length = cap) (few : rows.length ≤ 4000256)
    (next : ∀ v out' cap' a, CallSite E.sp fs g back v →
      Loaded H S base start E mine k v.mem n' old room last out' cap'
        (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  have free : InsertRoom 18446744073709551520#64 96 := by decide
  have eq : E.sp = E.sp + 18446744073709551520#64 + 96#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have low := E.slots free.2.2.2.1
  rw [insertSlots_spots] at low
  have frameLow := low _ (List.mem_singleton_self _)
  have frame : StackFrame S 4104 112 (E.sp + 18446744073709551520#64) :=
    ⟨(fixed.frame.callee (low := 4104) eq (by decide) (by decide) (by decide)).aligned,
      frameLow.trans fixed.frame.inside⟩
  have code := appendCode (out := out) (item := E.sp + slot) (ptr := t) (guard := E.guard)
    (g := g) (len := bytes.length) fixed.ses frame fixed.frame rfl fixed.inside few short user
  refine h.insert fixed mem short free (fun work => helpers.work fixed.ses work) code df full
    few le_rfl ?_ fun v out' cap' a site rest => next v out' cap' a site (insertRow_end ▸ rest)
  have link := call.link
  have top := call.top
  have linked := helpers.work fixed.ses h.stage.work
  have canary := (fixed.ses.canary h.stage.work).trans fixed.guard
  have first := h.stage.stack.first
  have last := h.stage.stack.last
  have stop := h.stage.stack.stop
  rw [← full] at stop
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have lower : E.sp - 8 = E.sp + 18446744073709551520#64 + 88#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [lower] at top
  rw [top] at link
  obtain ⟨pcU, r, f, mU, fsU⟩ := u
  obtain ⟨pc, tls, -, -, kept⟩ := call
  dsimp only at *
  subst pc tls
  obtain ⟨valid, t, path, done⟩ := appendEnter (f := f) linked
    (frame.room fixed.ses (by decide)) top kept fixed.ses.tls (frame.guard fixed.ses) canary link
    dst src read (fixed.apart.mono frameLow).reads first last stop few
  exact ⟨valid, t, path, done⟩

end BtcLean.Impl.ISA.X86.Interpreter
