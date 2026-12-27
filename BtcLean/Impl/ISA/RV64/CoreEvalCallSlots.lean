import BtcLean.Impl.ISA.RV64.CoreEvalInner
import BtcLean.Impl.ISA.RV64.CoreEvalRehouse
import BtcLean.Impl.ISA.RV64.CoreEvalTemp
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The slots of EvalScript during a call on RV64

  A function called by a handler works below the stack pointer of EvalScript.
  Its result goes to one slot above it.

  Checked claims:
  * The other slots at or above the stack pointer keep their values.
  * The words that the function saved below it are kept until it returns.
  * The contents of a temporary block survive steps that miss it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out a : Word} {E : EvalCall}
  {mine temp temp' rs : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {z : Word × Nat} {vals : List (Word × Word)}

/-- A slot of the frame at or above the stack pointer. -/
def InBody (z : Word × Nat) : Prop := z.1.toNat + z.2 ≤ 1744

instance (z : Word × Nat) : Decidable (InBody z) := inferInstanceAs (Decidable (_ ≤ _))

/-- A slot below the stack pointer. -/
def Beneath (z : Word × Nat) : Prop := 2 ^ 63 ≤ z.1.toNat ∧ z.1.toNat + z.2 ≤ 2 ^ 64

instance (z : Word × Nat) : Decidable (Beneath z) := inferInstanceAs (Decidable (_ ∧ _))

/-- The two kinds of slots do not overlap. -/
theorem InBody.apart {q : Word × Nat} (h : InBody z) (low : Beneath q) : SlotsApart q z := by
  obtain ⟨q1, i⟩ := q
  obtain ⟨z1, j⟩ := z
  unfold InBody at h
  unfold Beneath at low
  unfold SlotsApart
  dsimp only at *
  bv_omega

/-- A slot of the body belongs to the frame. -/
theorem InBody.fit (h : InBody z) : (z.1 + 65776#64).toNat + z.2 ≤ 67520 := by
  unfold InBody at h
  bv_omega

/-- Every slot at or above the stack pointer that is not in `o` keeps its
value. -/
def BodyKept (E : EvalCall) (o : Word × Nat) (m heap : Memory) : Prop :=
  ∀ z, InBody z → SlotsApart o z → readLE heap (E.sp + z.1) z.2 = readLE m (E.sp + z.1) z.2

/-- Two steps together. -/
theorem BodyKept.trans {o : Word × Nat} {out' : Memory} (h : BodyKept E o m heap)
    (k : BodyKept E o heap out') : BodyKept E o m out' := fun z up far =>
  (k z up far).trans (h z up far)

/-- Steps in lower slots, in the slot itself and outside the frame keep the
slots of the body. -/
theorem Stage.bodyKept (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : H.Keeps rs m heap)
    (each : ∀ r ∈ rs, Apart r S ∨ Part r (E.vec, 24) ∨
      ∃ q, r = (E.sp + q.1, q.2) ∧ (q = z ∨ Beneath q)) : BodyKept E z m heap := by
  intro y up far
  refine h.slotRead fixed keep up.fit fun r mem => ?_
  rcases each r mem with away | part | ⟨q, eq, same⟩
  · exact .inl away
  · exact .inr (.inl part)
  · refine .inr (.inr ⟨q, eq, ?_⟩)
    rcases same with rfl | low
    · exact far
    · exact up.apart low

/-- Saved words keep their values during such steps. -/
theorem Stage.savedKept (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (saved : Slots m E.sp vals) (keep : H.Keeps rs m heap) (up : InBody z)
    (fit : ∀ v ∈ vals, Beneath (v.1, 8) ∧ (v.1 + 65776#64).toNat + 8 ≤ 67520)
    (each : ∀ r ∈ rs, Apart r S ∨ Part r (E.vec, 24) ∨
      ∃ q, r = (E.sp + q.1, q.2) ∧ (q = z ∨ ∀ v ∈ vals, SlotsApart q (v.1, 8))) :
    Slots heap E.sp vals := by
  intro v mem
  refine (h.slotRead (z := (v.1, 8)) fixed keep (fit v mem).2 fun r mem' => ?_).trans (saved v mem)
  rcases each r mem' with away | part | ⟨q, eq, same⟩
  · exact .inl away
  · exact .inr (.inl part)
  · refine .inr (.inr ⟨q, eq, ?_⟩)
    rcases same with rfl | far
    · exact (up.apart (fit v mem).1).symm
    · exact far v mem

/-- The contents of a temporary block survive steps that miss it. -/
theorem Stage.tempData
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (own : ∀ b ∈ scriptBlocks a c, b ∈ temp) (fits : bytes.length ≤ c) (small : c ≤ 4000000)
    (keep : H.Keeps rs m heap) (gap : ∀ r ∈ rs, ∀ b ∈ scriptBlocks a c, Apart r b)
    (data : ShaReply.argument m a (word bytes.length) = bytes) :
    ShaReply.argument heap a (word bytes.length) = bytes := by
  by_cases none : c = 0
  · obtain rfl : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ShaReply.argument, word]
  have mem : (a, c) ∈ scriptBlocks a c := by simp [blocks_some none]
  refine (keep.argument ?_ ?_).trans data
  · rw [X86.Counts.value (by omega)]
    exact (h.tempOwned (own _ mem)).head _ fits
  · rw [X86.Counts.value (by omega)]
    exact Clear.apart (r := (a, bytes.length)) fun r mem' =>
      (gap r mem' _ mem).mono_right (Part.head fits)

/-- The order of the temporary blocks does not matter. -/
theorem Stage.reorder (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (order : temp.Perm temp') :
    Stage H S base start E mine k m n old room last out cap rows temp' := by
  have all : (stageBlocks old room out cap rows temp).Perm
      (stageBlocks old room out cap rows temp') :=
    List.Perm.append_left _ (List.Perm.append_left _ order)
  obtain ⟨news, trail, own⟩ := h.trail
  exact { h with
    work := h.work.perm (all.append_right mine)
    trail := ⟨news, trail, fun b mem => own b (all.mem_iff.mpr mem)⟩ }

end BtcLean.Impl.ISA.RV64.CoreEval
