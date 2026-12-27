import BtcLean.Impl.ISA.RV64.CoreEvalGrowFilled
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The larger block for the script stack on RV64

  This joins the prologue with the first storage call.

  Checked claims:
  * After the first call the routine owns the new block, and the stack has
    not changed.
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
  {mine rs news : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u v t : State} {rows : List StackRow} {bytes : List UInt8}
  {post : State → Prop}

/-- Slots that the storage calls and the later steps leave alone. -/
theorem grow_slots (frame : StackFrame S 4096 112 sp) (work : HeapWork H S base m mine k)
    (o : Word) (n : Nat) (fit : (o + 4096#64).toNat + n ≤ 4208)
    (gap : ∀ r ∈ rs, Apart r (sp + o, n)) : H.Owned m (sp + o) n ∧ Clear rs (sp + o) n :=
  ⟨work.owned (r := (sp + o, n)) ⟨S, List.mem_cons_self, frame.slot o n fit⟩,
    Clear.apart (r := (sp + o, n)) gap⟩

/-- The range below the stack pointer is far from every slot above it. -/
theorem callRange_far (o : Word) (n : Nat)
    (far : SlotsApart (18446744073709547520#64, 4096) (o, n)) :
    ∀ r ∈ [callRange sp], Apart r (sp + o, n) := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact far.spots

/-- The stack below the function is part of its range. -/
theorem growRange_low : ∃ r ∈ [growRange sp], Part (callRange sp) r :=
  ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩

/-- A call returns with the local variables. -/
theorem GrowHold.returned {t : Nat → Word} (h : GrowHold sp vec out cell k g t)
    (site : CallSite sp t back v) : GrowHold sp vec out cell k g v.regs :=
  h.keep fun j mem => by
    by_cases top : j = 2
    · subst top
      exact site.top.trans h.all.1.symm
    · exact site.kept j (by simp at mem; simp [saved]; omega)

/-- From the entry to the return of the first storage call. -/
theorem growStart (ses : Session p H lib S base cell) (linked : Linked p base)
    (ratio : StaticWord p H S base thirdAt 8 third) (limit : StaticWord p H S base mostAt 8 most)
    (frame : StackFrame S 4096 112 sp)
    (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (next : ∀ v, v.pc = growEntry + 446 → GrowHold sp vec out cell rows.length g v.regs →
      v.regs 23 = word (24 * rows.length) → v.regs 24 = item →
      v.regs 10 ≠ 0 → (v.regs 10).toNat % 8 = 0 →
      HeapWork H S base v.mem
        ((v.regs 10, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) (k + 1) →
      HeapTrail H [growRange sp] u.mem v.mem [(v.regs 10, 24 * grown rows.length)] →
      Slots v.mem sp (growSaved g (readLE base cell 8) back) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses
  have count : rows.length ≤ 4000256 := h.full.trans_le h.small
  have some : 0 < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  have code := linked.work ses work
  have read : Span p.readable vec 24 := span_part ses.read h.inside ⟨_, ses.last⟩
  have away {a : Word} {v : Word} (word : StaticWord p H S base a 8 v) :
      DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) a 8 := (word.away.mono
        frame.inside).reads
  obtain ⟨t, path, hold, r23, r24, pc, link, arg, keep, words⟩ :=
    growEnter (m := u.mem) (r := u.regs) code room h.call.top h.call.kept h.call.link
      (frame.seen ses work) h.dst h.pos h.src read h.vecEven
      (h.apart.mono_right (Part.head (k := 16) (by decide))).reads h.stack.first h.stack.last count
      (ratio.now work) ratio.read (away ratio) (limit.now work) limit.read (away limit)
  have slots : ∀ o ∈ [((8#64 : Word), 104)],
      (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4096 + 112 := by decide
  have start : HeapTrail H [growRange sp] u.mem u.mem [] := .start
  have work1 := frame.changes work keep slots
  have trail1 := start.changes keep (frame.owned work slots) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩)
  have entry : (⟨growEntry + 0, u.regs, u.mem⟩ : State) = u := by
    rw [show growEntry + 0 = u.pc from (BitVec.add_zero _).trans h.call.pc.symm]
  rw [entry] at path
  refine .code path (createGrantedLarge ses frame (by decide)
    ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ (by decide) work1 trail1 growRange_low arg
    (by omega) (by unfold largeLimit; omega) fun v site effect work2 trail2 => ?_)
  have own := grow_slots frame work1 8#64 104 (by decide) (callRange_far _ _ (by decide))
  exact next v site.pc (hold.returned site) ((site.kept 23 (by simp [saved])).trans r23)
    ((site.kept 24 (by simp [saved])).trans r24) effect.nonzero
    (by have := effect.aligned; omega) work2 trail2
    (words.keeps effect.keeps own.1 own.2 (by simp [growSaved]))

end BtcLean.Impl.ISA.RV64.CoreEval
