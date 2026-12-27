import BtcLean.Impl.ISA.Core.ExecUpdate
import BtcLean.Impl.ISA.RV64.CoreEvalTapRequest

/-!
  # The stores of a tapscript signature check on RV64

  EvalChecksig writes its saved registers, the result byte and the budget
  before it calls the Schnorr check or returns. The Schnorr check writes its
  stack block, the output cache in the execution data and the status. All of
  these places lie in the stack of the helper, in the frame of EvalScript, in
  the execution data or in the status. This module shows that such stores keep
  the state of the interpreter.

  Checked claims:
  * `Stage.tapChanges`: the stores of both calls keep the state.
  * `tap_opcode`, `tap_frame`: they keep the opcode and the other slots of the
    frame above the helper.
  * `tailHeld`: after the stores of the helper the execution data agrees with
    the reference state with the new budget.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Script (ExecState)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The places that the check may write: the stack of the helper, which holds
the block of the Schnorr check, the result byte, the execution data and the
status. -/
def callRanges (E : EvalCall) (o : Word) : List (Word × Nat) :=
  [helperRange (helperSp E), (E.sp + o, 1), (E.exec, 121), (E.err, 4)]

/-- What EvalChecksig writes before the tail call or the return: the saved
registers in its frame, the result byte and the budget. -/
def tailRanges (E : EvalCall) (o : Word) : List (Word × Nat) :=
  [(E.sp + 18446744073709551496#64, 120), (E.sp + o, 1), (E.exec + 80#64, 8)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {temp : List (Word × Nat)} {o : Word} {s : ExecState}

/-- The frame of the helper is the top of its stack range. -/
theorem helperSaved_part :
    Part (E.sp + 18446744073709551496#64, 120) (helperRange (helperSp E)) := by
  rw [helperRange_eq]
  have := Part.at_ (s := (E.sp + 18446744073709485840#64, 65776)) 65656#64 120
    (by decide : (65656#64).toNat + 120 ≤ 65776)
  rwa [BitVec.add_assoc] at this

/-- The frame of the helper as a range of its stack pointer. -/
theorem helperSaved_spots :
    spots (helperSp E) [(120#64, 120)] = [(E.sp + 18446744073709551496#64, 120)] := by
  simp only [spots, List.map_cons, List.map_nil, helperSp, List.cons.injEq, Prod.mk.injEq,
    and_true]
  bv_omega

/-- The places before the tail call are among those of the whole check. -/
theorem tail_call {r : Word × Nat} (mem : r ∈ tailRanges E o) :
    ∃ q ∈ callRanges E o, Part r q := by
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, by simp [callRanges], helperSaved_part⟩
  · exact ⟨_, by simp [callRanges], .refl⟩
  · exact ⟨(E.exec, 121), by simp [callRanges], Part.at_ (s := (E.exec, 121)) 80#64 8
      (by decide : (80#64).toNat + 8 ≤ 121)⟩

/-- Each of these places lies on the shared stack and is apart from the
script stack, the frame variables of the state and the opcode. -/
private theorem call_facts (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) {r : Word × Nat} (mem : r ∈ callRanges E o) :
    Part r S ∧ Apart r (E.vec, 24) ∧ (∀ z ∈ spots E.sp stageSlots, Apart r z) ∧
      Apart r (E.sp + 204#64, 4) ∧ ∃ q ∈ E.ranges, Part r q := by
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := exec.inside
  have apart := exec.apart
  have vec := exec.vec
  rw [size] at inside apart vec
  have slot204 : Part (E.sp + 204#64, 4) E.range := E.slot _ _ (by decide)
  have inRange : E.range ∈ E.ranges := List.mem_cons_self
  simp only [callRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨helperPart.trans fixed.frame.inside, fixed.apart.mono helperPart, ?_, ?_,
      ⟨_, inRange, helperPart⟩⟩
    · rw [helperRange_eq]
      exact List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709485840#64, 65776)])
        (by decide))
    · rw [helperRange_eq]
      exact SlotsApart.spots (r := (18446744073709485840#64, 65776)) (s := (204#64, 4))
        (by decide)
  · refine ⟨(outFrame place).trans fixed.frame.inside, fixed.apart.mono (outFrame place),
      List.forall_mem_singleton.mp (spots_apart (os := [(o, 1)])
        (by rcases place with rfl | rfl <;> decide)),
      SlotsApart.spots (r := (o, 1)) (s := (204#64, 4)) (by rcases place with rfl | rfl <;> decide),
      ⟨_, inRange, outFrame place⟩⟩
  · refine ⟨inside, vec, fun z mem => (apart.mono (E.slots stageSlots_fit z mem)).symm,
      (apart.mono slot204).symm, ⟨(E.exec, E.execSize), ?_, by rw [size]; exact .refl⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ exec.listed))
  · exact ⟨fixed.errInside, fixed.errVec.symm,
      fun z mem => (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm,
      (fixed.errApart.mono slot204).symm, ⟨_, by simp [EvalCall.ranges], .refl⟩⟩

/-- Each of these places lies on the shared stack. -/
theorem callRanges_part (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) {r : Word × Nat} (mem : r ∈ callRanges E o) :
    Part r S :=
  (call_facts fixed exec tap place mem).1

/-- The stores of the check keep the state. -/
theorem Stage.tapChanges (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E) (tap : E.version = 3#64)
    (place : OutSlot o) (keep : H.Quiet (callRanges E o) m heap) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  have facts {r : Word × Nat} (mem : r ∈ callRanges E o) := call_facts fixed exec tap place mem
  refine h.next fixed keep.keeps
    (fun _ mem => (facts mem).2.2.1) (fun _ mem => (facts mem).2.1)
    (fun _ mem => (h.away (facts mem).1).1)
    (fun _ mem b mem' => (h.away (facts mem).1).2 b (mem_stageBlocks mem')) (fun r mem => ?_)
    (h.work.quiet keep fun r mem => (facts mem).1)
  obtain ⟨q, own, part⟩ := (facts mem).2.2.2.2
  exact ⟨q, List.mem_append_left _ own, part⟩

/-- They keep the opcode in the frame. -/
theorem tap_opcode (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) (work : HeapWork H S base m mine k)
    (keep : H.Quiet (callRanges E o) m heap) :
    readLE heap (E.sp + 204#64) 4 = readLE m (E.sp + 204#64) 4 :=
  keep.keeps.read (work.owned (r := (E.sp + 204#64, 4)) ⟨S, List.mem_cons_self,
    (E.slot _ _ (by decide)).trans fixed.frame.inside⟩)
    (Clear.apart (r := (E.sp + 204#64, 4)) fun _ mem =>
    (call_facts fixed exec tap place mem).2.2.2.1)

/-- They keep a slot of the frame above the helper that misses the result
byte. -/
theorem tap_frame (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64) {q : Word} {i : Nat} (fit : (q + 65776#64).toNat + i ≤ 67520)
    (low : SlotsApart (18446744073709485840#64, 65776) (q, i)) (gap : SlotsApart (o, 1) (q, i))
    (work : HeapWork H S base m mine k) (keep : H.Quiet (callRanges E o) m heap) :
    readLE heap (E.sp + q) i = readLE m (E.sp + q) i := by
  have size : E.execSize = 121 := ite_eq_left tap
  have apart := exec.apart
  rw [size] at apart
  have slot : Part (E.sp + q, i) E.range := E.slot q i fit
  refine keep.keeps.read (work.owned (r := (E.sp + q, i)) ⟨S, List.mem_cons_self,
    slot.trans fixed.frame.inside⟩) (Clear.apart (r := (E.sp + q, i)) fun r mem => ?_)
  simp only [callRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · rw [helperRange_eq]
    exact SlotsApart.spots (r := (18446744073709485840#64, 65776)) (s := (q, i)) low
  · exact SlotsApart.spots (r := (o, 1)) (s := (q, i)) gap
  · exact (apart.mono slot).symm
  · exact (fixed.errApart.mono slot).symm

/-- Each place before the tail call is apart from the execution data or in
its budget. -/
theorem tailRanges_exec (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {r : Word × Nat} (mem : r ∈ tailRanges E o) :
    Apart r (E.exec, 121) ∨ Part r (E.exec + 36#64, 4) ∨ Part r (E.exec + 80#64, 41) := by
  have size : E.execSize = 121 := ite_eq_left tap
  have apart := exec.apart
  rw [size] at apart
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  have saved : Part (E.sp + 18446744073709551496#64, 120) E.range :=
    helperSaved_part.trans helperPart
  rcases mem with rfl | rfl | rfl
  · exact .inl (apart.mono saved)
  · exact .inl (apart.mono (outFrame place))
  · exact .inr (.inr (Part.head (by decide)))

/-- A place of the execution data apart from the budget misses the stores
before the tail call. -/
theorem tail_exec (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    (q : Word) (i : Nat) (fit : q.toNat + i ≤ 121) (gap : SlotsApart (80#64, 8) (q, i)) :
    Clear (tailRanges E o) (E.exec + q) i := by
  have apart := exec.apart
  rw [show E.execSize = 121 from ite_eq_left tap] at apart
  have part : Part (E.exec + q, i) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) q i fit
  have saved : Part (E.sp + 18446744073709551496#64, 120) E.range :=
    helperSaved_part.trans helperPart
  refine Clear.apart (r := (E.exec + q, i)) fun r mem => ?_
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact (apart.mono saved).mono_right part
  · exact (apart.mono (outFrame place)).mono_right part
  · exact gap.spots

/-- After the stores before the tail call the execution data agrees with
the reference state whose budget is `weight`. -/
theorem tailHeld {weight : Int} (exec : EvalExec S E) (tap : E.version = 3#64)
    (place : OutSlot o) (held : ExecHeld start m E.exec E.single s)
    (keep : Changes (tailRanges E o) m heap)
    (budget : readLE heap (E.exec + 80#64) 8 = BitVec.ofInt 64 weight) :
    ExecHeld start heap E.exec E.single { s with validationWeight := weight } := by
  have field (q : Word) (i : Nat) (fit : q.toNat + i ≤ 121) (gap : SlotsApart (80#64, 8) (q, i)) :
      readLE heap (E.exec + q) i = readLE m (E.exec + q) i :=
    keep.read (tail_exec exec tap place q i fit gap)
  refine held.stores keep (fun r mem => tailRanges_exec exec tap place mem) ?_ budget ?_
  · exact (field 36#64 4 (by decide) (by decide)).trans held.separator
  · intro hash some
    have cache : argument heap (E.exec + 88#64) 32#64 = argument m (E.exec + 88#64) 32#64 :=
      keep.argument (tail_exec exec tap place 88#64 32 (by decide) (by decide))
    rw [field 120#64 1 (by decide) (by decide), cache]
    exact held.filled hash some

end BtcLean.Impl.ISA.RV64.CoreEval
