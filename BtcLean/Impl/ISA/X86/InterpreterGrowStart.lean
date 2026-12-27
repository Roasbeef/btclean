import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.InterpreterGrowFilled

/-!
  # The larger block for the script stack on x86-64

  This joins the prologue with the first storage call, and the small
  steps before the second one.

  Checked claims:
  * After the first call the routine owns the new block, and the stack has
    not changed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp back vec out item ptr array a : Word}
  {mine rs news : List (Word × Nat)} {os : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u v : State} {rows : List StackRow} {bytes : List UInt8}
  {post : State → Prop}

/-- Slots that the storage calls and the later steps leave alone. -/
theorem grow_slots (frame : StackFrame S 4104 112 sp) (work : HeapWork H S base m mine k)
    (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
    (gap : ∀ r ∈ rs, Apart r (sp + o, n)) : H.Owned m (sp + o) n ∧ Clear rs (sp + o) n :=
  ⟨work.owned (r := (sp + o, n)) ⟨S, List.mem_cons_self, frame.slot o n fit⟩,
    Clear.apart (r := (sp + o, n)) gap⟩

/-- The range below the stack pointer is far from every slot above it. -/
theorem callRange_far (o : Word) (n : Nat)
    (far : SlotsApart (18446744073709547512#64, 4096) (o, n)) :
    ∀ r ∈ [callRange sp], Apart r (sp + o, n) := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact far.spots

/-- From the entry to the return of the first storage call. -/
theorem growStart (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp)
    (h : GrowCall p H S fs sp g m back vec out cap rows item ptr c bytes u)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine)
      (k + 1 + units (24 * grown rows.length)))
    (next : ∀ v, CallSite sp fs (growing out vec (word (24 * rows.length)) (g 15) rows.length)
        (growEntry + 540) v → v.regs 0 ≠ 0 →
      HeapWork H S base v.mem
        ((v.regs 0, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) (k + 1) →
      HeapTrail H [growRange sp] u.mem v.mem [(v.regs 0, 24 * grown rows.length)] →
      readLE v.mem (sp + 8#64) 8 = item → readLE v.mem (sp + 16#64) 8 = word (grown rows.length) →
      Slots v.mem sp (growSaved g (readLE base (fs + 40#64) 8) back) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have link := h.call.link
  have top := h.call.top
  have count : rows.length ≤ 4000256 := h.full.trans_le h.small
  have some : 0 < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  have low : sp + 112#64 - 8 = sp + 104#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [low] at top
  rw [top] at link
  have code := linked.work ses work
  have canary := ses.canary work
  have read : UserSpan p.readable vec 24 := span_part ses.read h.inside (by decide : 24 < 2 ^ 47)
  have first := h.stack.first
  have last := h.stack.last
  have dst := h.dst
  have pos := h.pos
  have src := h.src
  have pc := h.call.pc
  have tls := h.call.tls
  have kept := h.call.kept
  have df := h.direction
  have start : HeapTrail H [growRange sp] u.mem u.mem [] := .start
  obtain ⟨pcU, r, f, mU, fsU⟩ := u
  dsimp only at *
  subst pc tls
  rw [show growEntry = growEntry + 0 from (BitVec.add_zero _).symm]
  obtain ⟨-, t, path, heap, call, arg, itemAt, capAt, keep, saved⟩ :=
    growEnter (f := f) code room top kept ses.tls (frame.guard ses) canary link dst pos src
      (by simpa using read.field 0 16 (by decide))
      (by simpa using (h.apart.mono_right (Part.head (k := 16) (by decide))).reads) first last count
  have slots : ∀ o ∈ [((18446744073709551608#64 : Word), 112)],
      (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤ 4104 + 112 := by decide
  have work1 := frame.changes work keep slots
  have trail1 := start.changes keep (frame.owned work slots) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩)
  refine .code path (createBlockLarge ses frame (by decide) (by decide) call
    (path.direction.trans df) (by decide) work1 trail1
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩ arg (by omega)
    (by unfold largeLimit; omega) fun v site some keep2 work2 trail2 => ?_)
  have same (o : Word) (fit : (o + 4104#64).toNat + 8 ≤ 4216)
      (far : SlotsApart (18446744073709547512#64, 4096) (o, 8)) :
      readLE v.mem (sp + o) 8 = readLE t.mem (sp + o) 8 :=
    have own := grow_slots frame work1 o 8 fit (callRange_far o 8 far)
    keep2.read own.1 own.2
  refine next v site some work2 trail2 ((same _ (by decide) (by decide)).trans itemAt)
    ((same _ (by decide) (by decide)).trans capAt) ?_
  have own := grow_slots frame work1 40#64 72 (by decide) (callRange_far _ _ (by decide))
  exact saved.keeps keep2 own.1 own.2 (by simp [growSaved])

end BtcLean.Impl.ISA.X86.Interpreter
