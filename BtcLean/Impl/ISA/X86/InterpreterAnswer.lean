import BtcLean.Impl.ISA.X86.InterpreterDrop
import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.InterpreterStatic
import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # Replacing operands with an answer on x86-64

  EQUAL and CHECKSIG remove two operands and push one of the two static
  answers. Their machine code differs only in registers and addresses.

  Checked claims:
  * `Stage.popped`: the code that removes one element keeps the state, with
    and without a release.
  * `Stage.answered`: the code that copies an answer adds it to the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (encodeBool)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap out' : Memory} {fs old out a b back : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {g : Nat → Word} {u : State} {post Q : State → Prop}

/-- Every element can be read, and its contents are not on the shared stack. -/
theorem Stage.span (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (mem : row ∈ rows) :
    UserSpan p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
  by_cases none : rows[i].bytes = []
  · rw [none]
    exact ⟨⟨by simp; omega, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
      fun x _ hit => absurd hit (Nat.not_lt_zero _)⟩
  obtain ⟨b, own', part⟩ := (h.stack.rows i lt).inside none
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (row_block mem own')))
  have short := h.short _ mem
  exact ⟨fixed.ses.readable h.work (r := (rows[i].ptr, rows[i].bytes.length))
    ⟨b, List.mem_cons_of_mem _ own, part⟩ (by dsimp only; omega),
    ((h.work.away b own).mono part).symm⟩

/-- So can every header. -/
theorem Stage.header (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) {i : Nat}
    (lt : i < rows.length) : UserSpan p.readable (out + word (24 * i)) 24 := by
  have fits := h.stack.fits
  obtain ⟨b, mem, part⟩ := h.stack.header (i := i) (by omega)
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  exact fixed.ses.readable h.work (r := (out + word (24 * i), 24))
    ⟨b, List.mem_cons_of_mem _ own, part⟩ (by decide : 24 < 2 ^ 47)

/-- The slot of the opcode survives steps that miss it. -/
theorem Stage.opcode (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    {rs : List (Word × Nat)} (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (E.sp + 180#64, 4)) :
    readLE heap (E.sp + 180#64) 4 = readLE m (E.sp + 180#64) 4 :=
  keep.read (h.work.owned (r := (E.sp + 180#64, 4))
    ⟨S, List.mem_cons_self, fixed.frame.slot 180#64 4 (by decide)⟩)
    (Clear.apart (r := (E.sp + 180#64, 4)) gap)

/-- The header of the stack is not in that slot. -/
theorem vec_opcode (fixed : EvalFixed p H lib S base start fs E) :
    Apart (E.vec + 8#64, 8) (E.sp + 180#64, 4) :=
  ((fixed.apart.mono (E.slot 180#64 4 (by decide))).mono_right (vecEnd E)).symm

/-- The return link is not in that slot. -/
theorem link_opcode : ∀ q ∈ spots E.sp [(18446744073709551608#64, 8)],
    Apart q (E.sp + 180#64, 4) :=
  List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709551608#64, 8))
    (s := (180#64, 4)) (by decide))

/-- Nor is the stack of a called function. -/
theorem below_opcode : Apart (callRange E.sp) (E.sp + 180#64, 4) :=
  SlotsApart.spots (r := (18446744073709547512#64, 4096)) (s := (180#64, 4)) (by decide)

/-- A slot of the frame that the removal of an element does not touch. -/
def Quiet (os : List (Word × Nat)) (o : Word) (i : Nat) : Prop :=
  (o + 65760#64).toNat + i ≤ 67616 ∧
    ∀ z ∈ (18446744073709551608#64, 8) :: (18446744073709547512#64, 4096) :: os, SlotsApart z (o, i)

instance (os : List (Word × Nat)) (o : Word) (i : Nat) : Decidable (Quiet os o i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The code removes the top element. An element with a block needs a
release. -/
theorem Stage.popped (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) temp)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (run : CheckedArrives p u (fun t => ∃ heap, Changes (dropRanges E os) u.mem heap ∧
      readLE heap (E.vec + 8#64) 8 = nextPlace out rows ∧
      if row.ptr = 0 then Q t ∧ t.mem = heap
      else Calling E.sp fs g heap (HeapService.delete).base back t ∧ t.regs 7 = row.ptr ∧
        t.regs 6 = word row.cap))
    (none : ∀ t, t.directionFlag = false → Q t →
      (∀ o i, Quiet os o i → readLE t.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k t.mem n old room last out cap rows temp → Served p lib post t)
    (some : ∀ v, CallSite E.sp fs g back v →
      (∀ o i, Quiet os o i → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k v.mem n old room last out cap rows temp → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨header, -⟩ := h.top fixed
  obtain ⟨-, w, path, heap, keep, ended, rest⟩ := run
  have dropped := h.drop fixed keep gap fit ended
  have dfW := path.direction.trans df
  have kept1 (o : Word) (i : Nat) (quiet : Quiet os o i) :
      readLE heap (E.sp + o) i = readLE u.mem (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
      ⟨((fixed.apart.mono (E.slot o i quiet.1)).mono_right (vecEnd E)).symm,
        List.forall_mem_map.mpr fun z mem =>
          (quiet.2 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).spots⟩))
  refine .code path ?_
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, header.null.mpr null, scriptBlocks_none]
    rw [empty, List.nil_append, ← rest.2] at dropped
    exact none w dfW rest.1 (by rw [rest.2]; exact kept1) dropped
  · rw [ite_eq_right null] at rest
    obtain ⟨call, dst, count⟩ := rest
    rw [StackRow.blocks, blocks_some fun eq => null (header.null.mp eq),
      List.singleton_append] at dropped
    have link := link_changes call
    have stage := dropped.changes fixed link (by decide) (by decide)
    refine stage.destroy fixed call dfW user dst count (lt_of_le_of_lt header.small (by decide))
      fun v site keepV stageV => some v site (fun o i quiet => ?_) stageV
    have slot := fixed.frame.slot o i quiet.1
    refine (keepV.read (stage.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, slot⟩)
      (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
        ⟨(stage.tempAway (r := (row.ptr, row.cap)) (by simp)).mono_right slot,
          List.forall_mem_singleton.mpr
            (quiet.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).spots⟩))).trans ?_
    exact (link.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr
      (quiet.2 _ List.mem_cons_self).spots))).trans (kept1 o i quiet)

/-- A false answer needs no block. -/
theorem Stage.answeredFalse (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
      (some : rows.length < cap)
    (keep : Changes [(nextPlace out rows, 24), (E.vec + 8#64, 8)] m heap)
    (first : readLE heap (nextPlace out rows) 8 = 0)
    (end_ : readLE heap (nextPlace out rows + 8#64) 8 = 0)
    (stop : readLE heap (nextPlace out rows + 16#64) 8 = 0)
    (top : readLE heap (E.vec + 8#64) 8 = nextPlace out rows + 24#64) :
    Stage H S base start E mine k heap n old room last out cap
      (rows ++ [⟨0, 0, encodeBool false⟩]) temp :=
  Stage.publish (b := 0) (c := 0) (os := []) (temp := temp) fixed (by simpa [scriptBlocks] using h)
    some keep (by simp) (by simp) (h.skipKept fixed some (os := []) keep (by simp)) first
    (by simpa [word, encodeBool] using end_) stop rfl (by simp) (by simp [encodeBool])
    (by simp [ShaReply.argument, word, encodeBool]) top

/-- A true answer goes to a new block. -/
theorem Stage.answeredTrue (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows ((b, 1) :: temp))
    (some : rows.length < cap) (nonnull : b ≠ 0) (static : StaticVector p H S base
      (answerAt true) a (encodeBool true))
    (keep : Changes [(nextPlace out rows, 24)] m heap)
    (first : readLE heap (nextPlace out rows) 8 = b)
    (stop : readLE heap (nextPlace out rows + 16#64) 8 = b + 1#64)
    (more : Changes [(nextPlace out rows + 8#64, 8), (E.vec + 8#64, 8)]
      (storeLE 1 heap b (readLE heap a 1)) out')
    (end_ : readLE out' (nextPlace out rows + 8#64) 8 = b + 1#64)
    (top : readLE out' (E.vec + 8#64) 8 = nextPlace out rows + 24#64) :
    Stage H S base start E mine k out' n old room last out cap
      (rows ++ [⟨b, 1, encodeBool true⟩]) temp := by
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have byte : Changes ((b, 1) :: spots E.sp []) heap (storeLE 1 heap b (readLE heap a 1)) :=
    .store (off := 0) List.mem_cons_self (by decide) (by simp) _ _
  have parts : ∀ q ∈ (b, 1) :: spots E.sp [], Part q S ∨ q ∈ ((b : Word), 1) :: temp := by simp
    [spots]
  have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
  have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
  rw [BitVec.add_zero] at keep0
  have filled := staged.fill (os := []) fixed byte (by simp) (by simp)
  have apart : Apart (nextPlace out rows, 24) (E.vec, 24) :=
    (nextPlace_apart h some).1.mono_right fixed.inside
  have clear {o : Word} (sep : SlotsApart (8#64, 8) (o, 8)) (fit : o.toNat + 8 ≤ 24) :
      Clear [(nextPlace out rows + 8#64, 8), (E.vec + 8#64, 8)] (nextPlace out rows + o) 8 := by
    refine Clear.apart (r := (nextPlace out rows + o, 8)) (List.forall_mem_cons.mpr
      ⟨sep.spots, List.forall_mem_singleton.mpr ?_⟩)
    exact ((apart.mono (Part.at_ (s := (nextPlace out rows, 24)) o 8 fit)).mono_right
      (vecEnd E)).symm
  have clear0 := clear (o := 0#64) (by decide) (by decide)
  have clear16 := clear (o := 16#64) (by decide) (by decide)
  rw [BitVec.add_zero] at clear0
  have wide : Changes (pushRanges E out rows []) (storeLE 1 heap b (readLE heap a 1)) out' := by
    refine more.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self,
      vecField (nextPlace out rows)⟩, List.forall_mem_singleton.mpr
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩⟩)
  refine Stage.publish (b := b) (c := 1) (os := []) (temp := temp) fixed
    (by simpa [scriptBlocks] using filled) some wide (by simp) (by simp)
    (filled.skipKept fixed some (os := []) wide (by simp))
    ((more.read clear0).trans (keep0.trans first)) end_
    ((more.read clear16).trans (keep16.trans stop)) rfl
    ⟨fun eq => absurd eq (by decide), fun eq => absurd eq nonnull⟩ (by simp [encodeBool]) ?_ top
  exact copied_byte rfl (static.now staged.work).data

end BtcLean.Impl.ISA.X86.Interpreter
