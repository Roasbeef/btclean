import BtcLean.Impl.ISA.LoopLateHeader
import BtcLean.Impl.ISA.RV64.LoopFreed
import BtcLean.Impl.ISA.RV64.LoopVerifies
import BtcLean.Impl.ISA.RV64.LoopWitnessCode
import BtcLean.Impl.ISA.RV64.WitnessStartLongRuns

/-!
  # The return of verifyWitnessProgram with another stack table on RV64

  For a long witness the function may take another table for the main stack, and then it writes the
  header of the stack.

  Checked claims:
  * `Passing.late_frames`: Step and the loop keep their frames.
  * `Passing.late_breaks`: after an error of the function the loop returns this error.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {r : Nat → Word}
  {link back prog wit : Word} {S : Scripts} {program : List UInt8} {items : List Item}
  {n cost price room cap total : Nat} {ex : List (Word × Nat)}

/-- The changes of the call, as Step sees them. -/
theorem late_leaves (deep : 640 ≤ w.a.depth)
    (s : GoSpent j.H (w.a.sp - word 640 + word 384) ((w.a.sp - word 640 + word 392, 32) ::
      { verifyAsk j w heap prog program wit items room cap with total := total }.longWrites) price
        heap out) :
    GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) ::
      (spareRows j.pl cap ++ (j.pl.vm + 288, 24) :: lateWords j.pl)) price heap out := by
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) deep)
  have up : w.a.sp - word 640 + word 392 = w.a.sp - word 256 + word 8 := by
    rw [← at_, BitVec.add_assoc]
    rfl
  rw [at_, up] at s
  refine s.mono fun q mem => ?_
  have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, 0, zero _, show 0 + 32 ≤ 40 by decide⟩
  refine ⟨q, .tail _ ?_, 0, zero _, by omega⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_append_right _ (.head _)
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (List.mem_singleton.mp mem ▸ .tail _ (.head _))
  · exact List.mem_append_right _ (.tail _ (.tail _ mem))

/-- Step and the loop keep their frames. -/
theorem Passing.late_frames (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (E : Extra j w ex m)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) ::
      (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl)) price heap out) :
    GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl) price heap out ∧
      Keeps back j.pl.vm w.a.sp out ∧ Holding link j.pl.vm w.a.sp out := by
  have old : Primed (j.under 256) w m := h.ready.toPrimed
  have off : ∀ q ∈ ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl, Span w.a.Off q.1 q.2 :=
    fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (E q mem).1.off
      rcases List.mem_cons.mp mem with rfl | mem
      · exact old.header_owned.off
      · exact (h.ready.late_own q mem).off
  have clear : ∀ x, ¬w.a.Off x → Outside (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl) x := by
    intro x near q mem
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := q) inside
    exact near ((off q mem).2 o lt)
  exact ⟨spent_up h.frames.frame (by decide) h.frames.area.1 s,
    kept_frames h.frames.frame h.frames.area.1 h.frames.area.2 s clear h.keeps h.hold⟩

/-- After an error of the function the loop returns this error. -/
theorem Passing.late_breaks
    (h : Passing j w (btcdRV64ExecuteLoopBase + word 40) link n (turnWords j.pl) cost m heap)
    (F : Freed j w) (E : Extra j w ex m) (N : EndNeeds j lib S)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) ::
      (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl)) price heap out)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (bad : r 10 ≠ 0) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: (ex ++ stretchWords j w)) False m)
      ⟨btcdRV64EngineStepBase + word 768, r, out⟩ := by
  obtain ⟨up, keeps, hold⟩ := h.late_frames E s
  have total := header_spread h.spent up
  obtain ⟨same, frame, -, -⟩ := h.ready.toPrimed.spread_header E F.guard total
  have extra : j.extra (headless j.pl.vm w.I) out :=
    j.steady _ _ _ _ (F.extra _ _ h.ready.extra) fun x mem => ⟨mem, same x mem⟩
  have thin := frame.fewer (fun _ => And.left) F.guard
  have code := (N.code _ _ extra).step
  obtain ⟨read, _, align⟩ := h.frames.spans
  refine Served.block (Stepping.program_fails code.2.2 code.1 bad stack keeps.1
    (slot_first 8 read align (by decide) (by decide)))
    fun ⟨pc, r1, m1⟩ ⟨pc1, sp1, g1, _, res1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 res1 mem1
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1 mem1
  refine Served.block (Loop.breaks (w := { w with I := headless j.pl.vm w.I })
    (N.loop _ _ extra) thin h.frames.area.2 hold (sp1.trans (BitVec.sub_add_cancel _ _))
    (g1.trans thread) (by rw [res1]; exact bad))
    fun t ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, sp3, g3, iff_of_false res id, cost + price, ?_⟩
  rw [mem3]
  refine total.wider (fun q mem => ?_) le_rfl
  rcases List.mem_append.mp mem with mem | mem
  · exact .tail _ (List.mem_append_left _ mem)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · exact .tail _ (List.mem_append_right _ (turn_stretch mem))

end BtcLean.Impl.ISA.RV64.Loop
