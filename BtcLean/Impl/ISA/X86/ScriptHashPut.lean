import BtcLean.Impl.ISA.X86.ScriptHashExitCode
import BtcLean.Impl.ISA.X86.ScriptHashSnapshot

/-!
  # Single stores of VerifyScript on x86-64

  Checked claims:
  * A store to a slot adds one variable and keeps the state and the status.
  * A store to the status word keeps the state.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)
open BtcLean.Impl.ISA.X86.CheckSig (span_part)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' vec : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)}

/-- A store to a slot adds one variable. -/
theorem VerifyStage.put
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (o : Word) (n : Nat) {w w' : Word}
    (back : ∀ m a, readLE (storeLE n m a w) a n = w')
    (gap : ∀ z ∈ vectorSlots, SlotsApart (o, n) z) (fit : (o + 67648#64).toNat + n ≤ 68416)
    (away : ∀ z ∈ cellSlots vals, SlotsApart (o, n) z) :
    VerifyStage H S base start R mine k (storeLE n m (R.sp + o) w) ((o, n, w') :: vals)
      out cap rows out' cap' rows' temp := by
  have keep : Changes (spots R.sp [(o, n)]) m (storeLE n m (R.sp + o) w) := storeLE_changes
  refine h.changes (os := [(o, n)]) fixed keep (by simpa using gap) (by simpa using fit)
    fun v mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact back _ _
  · exact h.cells.changes keep (spots_apart (os := [(o, n)]) (by simpa using away)) v mem

/-- It keeps the status word. -/
theorem VerifyFixed.statusPut (fixed : VerifyFixed p H lib S base start fs R) (o : Word) (n : Nat)
    (fit : (o + 67648#64).toNat + n ≤ 68416) (w : Word) :
    readLE (storeLE n m (R.sp + o) w) R.err 4 = readLE m R.err 4 :=
  (storeLE_changes (a := R.sp + o) (n := n)).read (Clear.apart (r := (R.err, 4))
    (List.forall_mem_singleton.mpr (fixed.errApart.mono (R.slot o n fit))))

/-- A store to the status word keeps the state. -/
theorem VerifyStage.mark
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (w : Word)
    (fit : ∀ o ∈ cellSlots vals, (o.1 + 67648#64).toNat + o.2 ≤ 68416) :
    VerifyStage H S base start R mine k (storeLE 4 m R.err w) vals out cap rows out' cap'
      rows' temp := h.status fixed storeLE_changes fit

/-- The status word can be written. -/
theorem VerifyFixed.errOwn (fixed : VerifyFixed p H lib S base start fs R) :
    UserSpan p.writable R.err 4 :=
  span_part (r := (R.err, 4)) fixed.ses.write fixed.errInside
    (show 4 < 2 ^ 47 by decide)

/-- The three words of a vector header. -/
theorem VerifyStage.copyBounds
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp) :
    Bounds m R.sp 144#64 out' (out' + word (24 * rows'.length)) (out' + word (24 * cap')) :=
  ⟨h.copy.first, by simpa only [BitVec.add_assoc] using h.copy.last,
    by simpa only [BitVec.add_assoc] using h.copy.stop⟩

/-- The same for the stack. -/
theorem VerifyStage.stackBounds
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp) :
    Bounds m R.sp 112#64 out (out + word (24 * rows.length)) (out + word (24 * cap)) :=
  ⟨h.stack.first, by simpa only [BitVec.add_assoc] using h.stack.last,
    by simpa only [BitVec.add_assoc] using h.stack.stop⟩

end BtcLean.Impl.ISA.X86.ScriptHash
