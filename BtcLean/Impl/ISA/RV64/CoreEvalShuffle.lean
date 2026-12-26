import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps
import BtcLean.Impl.ISA.RV64.CoreEvalRetop
import BtcLean.Impl.ISA.RV64.CoreEvalSlice
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # Opcodes that rearrange the stack on RV64

  Every handler of such an opcode first tests that there are enough
  elements. If one is missing, it writes the status 17 and leaves the loop.

  Checked claims:
  * `StackGrows.shuffle`: a handler agrees with the reference if it does so
    with enough elements and its test for a missing element is right.
  * `Recounted.checking`: a handler that has counted the elements itself
    goes on to the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode ScriptError)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out : Word} {E : EvalCall} {mine temp : List (Word × Nat)}
  {i j k n room cap count cost pc need : Nat} {last : List UInt8}
  {rows front mid : List StackRow} {op : UInt8} {o : Opcode} {u t : State} {post : State → Prop}

/-- The size check follows. -/
theorem Recounted.checking (h : Recounted E count t) (size : rows.length = count)
    (stage : Stage H S base start E mine k t.mem n old room last out cap rows [])
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post t :=
  next t old room last out cap rows h.1 h.2.1 h.2.2.1 h.2.2.2.1 (size ▸ h.2.2.2.2) rfl stage

/-- The last elements of a stack that has enough of them. -/
theorem top_rows (le : need ≤ rows.length) : ∃ front mid, rows = front ++ mid ∧ mid.length = need :=
  ⟨rows.take (rows.length - need), rows.drop (rows.length - need),
    (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩

/-- The headers of the last elements, and what the code can use. The first of
them is at `head`. -/
theorem Stage.tops (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ mid) temp) :
    ∃ head, head = out + word (24 * front.length) ∧
      (∀ i (lt : i < mid.length), HeaderOf m (head + word (24 * i)) mid[i]) ∧
      Body p m E out (front.length + mid.length) cap := by
  refine ⟨_, rfl, fun i lt => ?_, by simpa only [List.length_append] using h.body fixed⟩
  have header := h.headers (i := front.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at header
  simp only [Nat.add_sub_cancel_left] at header
  rwa [BitVec.add_assoc, X86.Counts.add, ← Nat.mul_add]

/-- A handler that rearranges the stack agrees with the reference if it
does so with enough elements. It may call the helpers of the interpreter and
read the opcode in the frame. -/
theorem StackGrows.shuffle (o : Opcode) (need : Nat) (enter : FewCode pc (need - 1))
    (pos : 0 < need) (place : target op = evalEntry + BitVec.ofNat 64 pc)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.applyShuffle o s)
    (short : ∀ stack : List (List UInt8), stack.length < need →
      Script.Interpreter.shuffle o stack = none)
    (main : ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
      {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
      {old : Word} {room : Nat} {last : List UInt8} {out : Word} {cap : Nat}
      {front mid : List StackRow} {u : State} {post : State → Prop},
      StackHelpers p base → readLE u.mem (E.sp + 204#64) 4 = word op.toNat →
      EvalFixed p H lib S base start cell E →
      Stage H S base start E mine (k + (cost + wide (front ++ mid).length)) u.mem n old room last
        out cap (front ++ mid) [] →
      EvalSite E (evalEntry + BitVec.ofNat 64 pc) u → mid.length = need →
      front.length + need ≤ 4000000 →
      (∀ result, Script.Interpreter.shuffle o (stackItems (front ++ mid)) = some result →
        Checking p H lib post S base start E mine k n result) → Served p lib post u) :
    StackGrows cost op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have few := at_.few
  have site := at_.site
  rw [place] at site
  rw [same] at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  by_cases enough : need ≤ rows.length
  · obtain ⟨front, mid, rfl, size⟩ := top_rows enough
    rw [List.length_append, size] at few
    refine main around.services.helpers at_.opcode fixed h site size few fun result is => ?_
    rw [is] at done
    exact done
  · rw [short _ (by rw [stackItems_length]; omega)] at done
    have body := h.body fixed
    obtain ⟨pcU, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, failed⟩ := enter body hold (by omega)
    exact .code path (Failing.next done fixed h hold failed (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
