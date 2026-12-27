import BtcLean.Impl.ISA.RV64.CoreScriptHashFree
import BtcLean.Impl.ISA.RV64.CoreScriptHashPushCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashSnapshot

/-!
  # Single steps of VerifyScript on RV64

  Checked claims:
  * A store to a slot adds one variable and keeps the state.
  * A store to the status word keeps the state.
  * A function that uses only the stack below the frame keeps the state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open CoreSpend hiding Linked

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' inner : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k n cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)}

/-- A store to a slot adds one variable. -/
theorem VerifyStage.put
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (o : Word) (n : Nat) {w w' : Word}
    (back : ∀ m a, readLE (storeLE n m a w) a n = w')
    (gap : ∀ z ∈ vectorSlots, SlotsApart (o, n) z) (fit : (o + 68496#64).toNat + n ≤ 69216)
    (away : ∀ z ∈ cellSlots vals, SlotsApart (o, n) z) :
    VerifyStage H S base start R mine k (storeLE n m (R.sp + o) w) ((o, n, w') :: vals)
      out cap rows out' cap' rows' temp := by
  have keep : Changes (spots R.sp [(o, n)]) m (storeLE n m (R.sp + o) w) := storeLE_changes
  refine h.changes (os := [(o, n)]) fixed keep (by simpa using gap) (by simpa using fit)
    fun v mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact back _ _
  · exact h.cells.changes keep (spots_apart (os := [(o, n)]) (by simpa using away)) v mem

/-- A store to an unused slot changes nothing that the state describes. -/
theorem VerifyStage.spill
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (o : Word) (n : Nat) {w : Word}
    (gap : ∀ z ∈ vectorSlots, SlotsApart (o, n) z) (fit : (o + 68496#64).toNat + n ≤ 69216)
    (away : ∀ z ∈ cellSlots vals, SlotsApart (o, n) z) :
    VerifyStage H S base start R mine k (storeLE n m (R.sp + o) w) vals out cap rows out' cap'
      rows' temp := by
  have keep : Changes (spots R.sp [(o, n)]) m (storeLE n m (R.sp + o) w) := storeLE_changes
  exact h.changes (os := [(o, n)]) fixed keep (by simpa using gap) (by simpa using fit)
    (h.cells.changes keep (spots_apart (os := [(o, n)]) (by simpa using away)))

/-- A store to the status word keeps the state. -/
theorem VerifyStage.mark
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (w : Word) (above : Above vals) :
    VerifyStage H S base start R mine k (storeLE 4 m R.err w) vals out cap rows out' cap'
      rows' temp := h.status fixed storeLE_changes fun z mem => (above z mem).2

/-- The three words of the header of the copy. -/
theorem VerifyStage.copyBounds
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp) :
    Bounds m R.sp 80#64 out' (out' + word (24 * rows'.length)) (out' + word (24 * cap')) :=
  ⟨h.copy.first, by simpa only [BitVec.add_assoc] using h.copy.last,
    by simpa only [BitVec.add_assoc] using h.copy.stop⟩

/-- The same for the stack. -/
theorem VerifyStage.stackBounds
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp) :
    Bounds m R.sp 56#64 out (out + word (24 * rows.length)) (out + word (24 * cap)) :=
  ⟨h.stack.first, by simpa only [BitVec.add_assoc] using h.stack.last,
    by simpa only [BitVec.add_assoc] using h.stack.stop⟩

/-- The range of a function that uses only the stack below the frame. -/
theorem VerifyCall.below (R : VerifyCall) {low taken : Nat} (at_ : R.sp = inner + word taken)
    (fit : low + taken ≤ 4096) :
    Part (inner - BitVec.ofNat 64 low, low + taken) (R.sp + 18446744073709547520#64, 4096) := by
  have := Part.at_ (s := (R.sp + 18446744073709547520#64, 4096))
    (BitVec.ofNat 64 (4096 - taken - low)) (low + taken) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      omega)
  have eq : R.sp + 18446744073709547520#64 + BitVec.ofNat 64 (4096 - taken - low) =
      inner - BitVec.ofNat 64 low := by
    rw [at_, BitVec.eq_sub_iff_add_eq, word, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, show (18446744073709547520#64 : Word) =
        BitVec.ofNat 64 (2 ^ 64 - 4096) by decide, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show taken + (2 ^ 64 - 4096 + (4096 - taken - low + low)) = 2 ^ 64 by omega]
    exact BitVec.add_zero _
  rwa [eq] at this

/-- Such a function keeps the state. -/
theorem VerifyStage.leaf
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    {rs : List (Word × Nat)} (keep : Changes rs m heap)
    (part : ∀ r ∈ rs, Part r (R.sp + 18446744073709547520#64, 4096)) :
    VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows' temp := by
  have keep' : Changes (spots R.sp scratchSlots) m heap := keep.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, part r mem⟩
  exact h.changes fixed keep' (by decide) (by decide) (h.cells.changes keep' (spots_apart
    (List.forall_mem_singleton.mpr fun z mem => (above z mem).1)))

/-- What such a function needs to know about its frame. -/
theorem VerifyStage.leafReady
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) {low taken : Nat}
    (at_ : R.sp = inner + word taken) (even : taken % 16 = 0) (fit : low + taken ≤ 4096) :
    Room p low taken 0 inner ∧
      GuardSeen p m (inner - BitVec.ofNat 64 low) (low + taken) R.cell R.guard := by
  have frame := fixed.frame.callee (inner := inner) (taken := taken) (low := low) at_ even
    (by omega) (by decide)
  exact ⟨frame.room fixed.ses, fixed.guard ▸ frame.seen fixed.ses h.work⟩

/-- A script of the caller is apart from its range. -/
theorem ScriptInput.below {obj data : Word} {code : List UInt8} {low taken limit : Nat}
    (script : ScriptInput p H start R.ranges obj data code limit) (at_ : R.sp = inner + word taken)
    (fit : low + taken ≤ 4096) :
    Apart (inner - BitVec.ofNat 64 low, low + taken) (obj, 32) ∧
      Apart (inner - BitVec.ofNat 64 low, low + taken) (data, code.length) := by
  have ranges : R.range ∈ R.ranges := by simp [VerifyCall.ranges]
  have slot := (R.below at_ fit).trans (R.slot 18446744073709547520#64 4096 (by decide))
  exact ⟨(script.objectClear _ ranges).mono slot, (script.clear _ ranges).mono slot⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
