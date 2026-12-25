import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalDrop
import BtcLean.Impl.ISA.RV64.CoreEvalTemp
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # Elements of the script stack and their removal on RV64

  Several handlers remove the top element. Its block, if it has one, goes
  to operator delete.

  Checked claims:
  * `Stage.popped`: after the removal the rest of the stack, the temporary
    blocks and the slots of the handler are the same.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out t back : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n c j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {vals : List (Nat × Word)} {u : State}
  {post Q : State → Prop}

/-- The contents of a temporary block survive stores in the frame. -/
theorem Stage.tempBytes (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start cell E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) (mem : (t, c) ∈ temp)
    (le : j ≤ c) (short : j < 2 ^ 64) :
    ShaReply.argument heap t (word j) = ShaReply.argument m t (word j) := by
  refine keep.argument ?_
  rw [X86.Counts.value short]
  refine Clear.apart (r := (t, j)) fun r mem' => ?_
  exact (((h.tempAway mem).mono_right
    ((E.slots fit r mem').trans fixed.frame.inside)).mono (.head le)).symm

/-- A single byte is a range of length one. -/
theorem copied_byte {a b : Word} {bytes : List UInt8} (one : bytes.length = 1)
    (data : ShaReply.argument heap a (word bytes.length) = bytes) :
    ShaReply.argument (storeLE 1 heap b (readLE heap a 1)) b (word bytes.length) = bytes := by
  refine Eq.trans (slice_congr (by omega) fun i lt => ?_) data
  obtain rfl : i = 0 := by omega
  simp [storeLE, readLE, word]

/-- Every element can be read, and its contents are not on the shared stack. -/
theorem Stage.span (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (mem : row ∈ rows) :
    Span p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
  by_cases none : rows[i].bytes = []
  · rw [none]
    exact ⟨⟨by simp; omega, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
      fun x _ hit => absurd hit (Nat.not_lt_zero _)⟩
  obtain ⟨b, own', part⟩ := (h.stack.rows i lt).inside none
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (row_block mem own')))
  exact ⟨fixed.ses.readable h.work (r := (rows[i].ptr, rows[i].bytes.length))
    ⟨b, List.mem_cons_of_mem _ own, part⟩, ((h.work.away b own).mono part).symm⟩

/-- So can every header. -/
theorem Stage.header (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) {i : Nat}
    (lt : i < rows.length) : Span p.readable (out + word (24 * i)) 24 := by
  have fits := h.stack.fits
  obtain ⟨b, mem, part⟩ := h.stack.header (i := i) (by omega)
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  exact fixed.ses.readable h.work (r := (out + word (24 * i), 24))
    ⟨b, List.mem_cons_of_mem _ own, part⟩

/-- A slot of the frame that the removal of an element does not touch. -/
def Quiet (os : List (Word × Nat)) (o : Word) (i : Nat) : Prop :=
  (o + 65776#64).toNat + i ≤ 67520 ∧
    ∀ z ∈ (18446744073709547520#64, 4096) :: os, SlotsApart z (o, i)

instance (os : List (Word × Nat)) (o : Word) (i : Nat) : Decidable (Quiet os o i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- These slots and the contents of the temporary blocks are the same. -/
def Untouched (E : EvalCall) (os temp : List (Word × Nat)) (m heap : Memory) : Prop :=
  (∀ o i, Quiet os o i → readLE heap (E.sp + o) i = readLE m (E.sp + o) i) ∧
    ∀ b ∈ temp, ShaReply.argument heap b.1 (word b.2) = ShaReply.argument m b.1 (word b.2)

/-- The code removes the top element. An element with a block needs a
release. The registers `vals` keep their values. -/
theorem Stage.popped (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) temp)
    (even : back.toNat % 2 = 0) (held : ∀ v ∈ vals, v.1 ∈ saved)
    (small : ∀ b ∈ temp, b.2 < 2 ^ 64)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (run : CheckedArrives p u fun t => Changes (dropRanges E os) u.mem t.mem ∧
      readLE t.mem (E.vec + 8#64) 8 = nextPlace out rows ∧ EvalHold E t.regs ∧
      Regs vals t.regs ∧
      if row.ptr = 0 then Q t
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = back ∧ t.regs 10 = row.ptr ∧
        t.regs 11 = word row.cap)
    (none : ∀ t, Q t → EvalHold E t.regs → Regs vals t.regs → Untouched E os temp u.mem t.mem →
      Stage H S base start E mine k t.mem n old room last out cap rows temp → Served p lib post t)
    (some : ∀ v, v.pc = back → EvalHold E v.regs → Regs vals v.regs →
      Untouched E os temp u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) :
    Served p lib post u := by
  obtain ⟨header, -⟩ := h.top fixed
  obtain ⟨w, path, keep, ended, hold, regs, rest⟩ := run
  have dropped := h.drop fixed keep gap fit ended
  have inS := dropRanges_inside fixed fit
  have same (b : Word × Nat) (mem : b ∈ temp) :
      ShaReply.argument w.mem b.1 (word b.2) = ShaReply.argument u.mem b.1 (word b.2) := by
    refine keep.argument ?_
    rw [X86.Counts.value (small b mem)]
    exact Clear.apart (r := b) fun r own => ((h.tempAway mem).mono_right (inS r own)).symm
  have kept1 (o : Word) (i : Nat) (quiet : Quiet os o i) :
      readLE w.mem (E.sp + o) i = readLE u.mem (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
      ⟨((fixed.apart.mono (E.slot o i quiet.1)).mono_right (vecEnd E)).symm,
        List.forall_mem_map.mpr fun z mem => (quiet.2 z (List.mem_cons_of_mem _ mem)).spots⟩))
  refine .code path ?_
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, header.null.mpr null, scriptBlocks_none]
    rw [empty, List.nil_append] at dropped
    exact none w rest hold regs ⟨kept1, same⟩ dropped
  · rw [ite_eq_right null] at rest
    obtain ⟨pc, link, dst, count⟩ := rest
    rw [StackRow.blocks, blocks_some fun eq => null (header.null.mp eq),
      List.singleton_append] at dropped
    refine dropped.destroy fixed ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ even dst count
      (lt_of_le_of_lt header.small (by decide))
      fun v site keepV stageV => some v site.pc (hold.back site) (regs.back site held)
        ⟨fun o i quiet => ?_, fun b mem => ?_⟩ stageV
    · have slot := fixed.frame.slot o i quiet.1
      refine (keepV.read (dropped.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, slot⟩)
        (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
          ⟨(dropped.tempAway (r := (row.ptr, row.cap)) (by simp)).mono_right slot,
            List.forall_mem_singleton.mpr (quiet.2 _ List.mem_cons_self).spots⟩))).trans ?_
      exact kept1 o i quiet
    · refine (keepV.argument ?_ ?_).trans (same b mem) <;> rw [X86.Counts.value (small b mem)]
      · exact dropped.tempOwned (List.mem_cons_of_mem _ mem)
      · have apart := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
          dropped.work.apart).1).2.1).2.1
        exact Clear.apart (r := b) (List.forall_mem_cons.mpr
          ⟨(List.pairwise_cons.mp apart).1 b mem, List.forall_mem_singleton.mpr
            ((dropped.tempAway (List.mem_cons_of_mem _ mem)).mono_right
              (fixed.frame.slot 18446744073709547520#64 4096 (by decide))).symm⟩)

end BtcLean.Impl.ISA.RV64.CoreEval
