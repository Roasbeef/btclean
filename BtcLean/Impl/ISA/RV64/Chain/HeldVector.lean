import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # A vector that a function keeps on its stack

  Several functions of Core have a vector of bytes as a local variable. The
  object lies in the frame, and the block of the vector is new since the call.

  Checked claims:
  * `HeldVector.after`: the vector survives changes of other parts of the frame
    and of other new blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {vec b : Word} {c spent : Nat}
  {S : Word × Nat} {T : List (Word × Nat)} {data : List UInt8} {m mid heap : Memory}

/-- The local vector at `vec` of a function with the stack `S`. The memory was
`m` when the function started. -/
structure HeldVector (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (vec : Word)
    (m : Memory) (spent : Nat) (data : List UInt8) (b : Word) (c : Nat) (heap : Memory) :
    Prop where
  /-- The vector. -/
  vector : ByteVector p H vec data b c heap
  /-- Its block was not in use at the start. -/
  fresh : Unused H m (b, c)
  /-- So far only the stack and new blocks have changed. -/
  since : Since H [] [S] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap

/-- The block is apart from every range that was in use. -/
theorem HeldVector.away (h : HeldVector p H S vec m spent data b c heap) {a : Word} {k : Nat}
    (own : H.Owned m a k) : Apart (b, c) (a, k) := h.fresh.apart own

/-- A vector survives a step that may return other blocks. -/
theorem ByteVector.past {a : Word} {gone : List (Word × Nat)} {k : Nat}
    (h : ByteVector p H a data b c heap) (step : Since H gone T k heap mid)
    (taken : H.Owned heap a 24) (one : ∀ q ∈ gone ++ T, Apart q (a, 24))
    (two : ∀ q ∈ gone ++ T, Apart q (b, c)) (some : ∀ g ∈ gone, 0 < g.2) :
    ByteVector p H a data b c mid := by
  have object : Copy heap mid a a 24 := keeps_copy step.keeps taken one
  have block : Copy heap mid b b c := keeps_copy step.keeps h.taken two
  obtain ⟨first, last, edge, fit, small, wrap, own, live, same⟩ := h
  refine ⟨by rv_fact, by rv_fact, by rv_fact, fit, small, wrap, own, live.imp id ?_,
    same.copied (copy_head block fit)⟩
  rintro ⟨pos, nonzero, live⟩
  refine ⟨pos, nonzero, step.blocks _ _ pos nonzero live fun g mem eq => ?_⟩
  refine two g (List.mem_append_left _ mem) b ?_ ?_
  · rw [Hits, eq, BitVec.sub_self]
    exact some g mem
  · rw [Hits, BitVec.sub_self]
    exact pos

/-- The vector survives a step that changes other parts of the stack and new
blocks. The step may return such blocks. -/
theorem HeldVector.after {gone : List (Word × Nat)} {k : Nat}
    (h : HeldVector p H S vec m spent data b c heap) (step : Since H gone T k heap mid)
    (still : Frozen p heap mid) (taken : H.Owned m S.1 S.2) (object : Part (vec, 24) S)
    (back : ∀ g ∈ gone, 0 < g.2 ∧ Unused H m g ∧ Apart g (b, c))
    (parts : ∀ q ∈ T, (Part q S ∧ Apart q (vec, 24)) ∨ Unused H m q ∧ Apart q (b, c)) :
    HeldVector p H S vec m (spent + k) data b c mid := by
  obtain ⟨vector, fresh, since, same⟩ := h
  have mine : H.Owned m vec 24 := taken_part taken object
  refine ⟨vector.past step (since.owned mine) (fun q mem => ?_) (fun q mem => ?_)
    fun g mem => (back g mem).1, fresh, since.trans step (fun g mem => ⟨(back g mem).1,
      (back g mem).2.1⟩) fun q mem => ?_, same.trans still⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact (back q mem).2.1.apart mine
    · rcases parts q mem with ⟨_, gap⟩ | ⟨new, _⟩
      · exact gap
      · exact new.apart mine
  · rcases List.mem_append.mp mem with mem | mem
    · exact (back q mem).2.2
    · rcases parts q mem with ⟨part, _⟩ | ⟨_, gap⟩
      · exact ((fresh.apart (a := S.1) (n := S.2) taken).mono_right part).symm
      · exact gap
  · exact (parts q mem).imp (fun h => ⟨S, .head _, h.1⟩) fun h => h.1

end BtcLean.Impl.ISA.RV64.Chain
