import BtcLean.Impl.ISA.GoLocals
import BtcLean.Impl.ISA.RV64.GoSlot

/-!
  # The budget of signature operations in btcd's tapscript context

  The context of a script path holds a signed count at offset 60. Every
  signature that is not empty lowers this count by 50. This is the only store of
  the opcode to an object of the engine. The other fields of the context are
  inputs that never change.

  Checked claims:
  * The store changes neither the frame nor the inputs nor the runtime's records.
  * Changes of the frame before and after the store do not touch the budget.
  * The lower count is the stored one, and its sign tells whether 50 was too much.
  * The count that remains is the validation weight of the Script interpreter.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The context at `x` holds the budget `w`, and the opcode may change it. The
addresses `I` are the inputs. -/
structure Budget (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (m : Memory)
    (x : Word) (w : BitVec 32) : Prop where
  /-- The budget can be read. -/
  read : Span p.readable (x + 60) 4
  /-- The budget can be written. -/
  write : Span p.writable (x + 60) 4
  /-- It lies outside the stack area. -/
  off : Span a.Off (x + 60) 4
  /-- A runtime call leaves it alone. -/
  safe : Span (H.Safe a.sp m) (x + 60) 4
  /-- It is no input. -/
  apart : Span (fun y => ¬I y) (x + 60) 4
  /-- Its value. -/
  value : readLE m (x + 60) 4 = w.zeroExtend 64
  /-- It is not negative. -/
  sign : 0 ≤ w.toInt

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g x b y : Word}
  {I J : Word → Prop} {start first m : Memory} {area : List (Nat × Nat)} {l : Fields}
  {cost n : Nat} {w v : BitVec 32}

/-- An address that a range avoids lies outside it. -/
theorem outside_of_avoids (span : Span (fun y => ¬J y) b n) (mem : J y) : Outside [(b, n)] y := by
  intro r one
  obtain rfl := List.mem_singleton.mp one
  dsimp only
  by_contra! inside
  have bad := span.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mem

/-- The memory after the store of the budget `v`. -/
def tallied (m : Memory) (x : Word) (v : BitVec 32) : Memory :=
  storeLE 4 m (x + 60) (v.zeroExtend 64)

/-- A store of four bytes depends only on the low half of the word. -/
theorem store_low {u v : Word} (same : u.truncate 32 = v.truncate 32) (m : Memory) (a : Word) :
    storeLE 4 m a u = storeLE 4 m a v := by
  funext y
  unfold storeLE
  dsimp only
  split
  · rename_i small
    generalize (y - a).toNat = k at small ⊢
    interval_cases k <;> (revert same; simp only [Nat.reduceMul]; bv_decide)
  rfl

/-- The store spares the runtime's records. -/
theorem Budget.spare (h : Budget p H a I m x w) (other : Memory) (v : BitVec 32) (y : Word)
    (mem : H.records y) : tallied other x v y = other y := by
  have span : Span (fun y => ¬H.records y) (x + 60) 4 := h.safe.mono fun _ s => s.user
  have out := outside_of_avoids span mem _ (List.mem_singleton_self _)
  unfold tallied storeLE
  exact ite_eq_right (Nat.not_lt.mpr out)

/-- The store changes only the budget. -/
theorem Budget.effect (h : Budget p H a I m x w) (other : Memory) (v : BitVec 32) :
    GoEffect p C H a.sp [(x + 60, 4)] 0 other (tallied other x v) :=
  .plain (h.spare other v) fun _ _ off =>
    ite_eq_right (Nat.not_lt.mpr (off _ (List.mem_singleton_self _)))

/-- The store keeps the inputs and the known words of the frame. The changes of
the frame are the same as without the store. -/
theorem Budget.charge (h : Budget p H a I first x w) (v : BitVec 32)
    (k : GoLocals C p H a g I start first area l cost m) :
    GoLocals C p H a g I start (tallied first x v) area l cost (tallied m x v) where
  frame := k.frame.after (C := C) (h.effect m v) fun _ mem => outside_of_avoids h.apart mem
  effect := by
    have early := h.spare first v
    have late := h.spare m v
    have undo : ∀ y, H.records y → first y = tallied first x v y := fun y mine =>
      (early y mine).symm
    refine ⟨?_, fun y safe off => ?_, fun tab t => (k.effect.tables tab (t.same undo)).same late,
      fun c => (k.effect.cached (c.same undo)).same late⟩
    · simpa using (GoHeap.Grown.plain undo).trans (k.effect.grown.then late)
    unfold tallied storeLE
    dsimp only
    split
    · rfl
    exact k.effect.kept y (safe.grown (.plain undo)) off
  holds q mem := by
    refine ((h.effect (C := C) m v).read (k.frame.slot (k.inside q mem)) fun r one => ?_).trans
      (k.holds q mem)
    obtain rfl := List.mem_singleton.mp one
    exact (k.frame.held.apart h.off (k.inside q mem)).flip
  inside := k.inside
  cached := (h.effect (C := C) m v).cached k.cached

/-- Changes of the frame keep the budget. -/
theorem Budget.now (h : Budget p H a I first x w)
    (k : GoLocals C p H a g I start first area l cost m) (fits : ∀ r ∈ area, r.1 + r.2 ≤ a.top) :
    Budget p H a I m x w :=
  { h with
    safe := h.safe.mono fun _ s => s.grown k.effect.grown
    value := by
      refine (k.effect.read h.safe fun r one => ?_).trans h.value
      obtain ⟨q, mem, rfl⟩ := List.mem_map.mp one
      exact k.frame.held.apart h.off (fits q mem) }

/-- The sign of the new count tells whether the budget was too small. -/
theorem Budget.spent (h : Budget p H a I m x w) : (w - 50).slt 0 = decide (w.toInt < 50) := by
  have sign := h.sign
  rw [show (0 : Int) = (0 : BitVec 32).toInt from rfl, ← BitVec.sle_iff_toInt_le] at sign
  have rule : (w.toInt < 50) = (w.slt 50 = true) := by
    rw [BitVec.slt_iff_toInt_lt]
    rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, rule]
  revert sign
  bv_decide

/-- The next signature finds the new budget. -/
theorem Budget.next (h : Budget p H a I m x w) (enough : 50 ≤ w.toInt) :
    Budget p H a I (tallied m x (w - 50)) x (w - 50) :=
  { h with
    safe := h.safe.mono fun _ s => s.grown (.plain (h.spare m (w - 50)))
    value := by
      rw [tallied, RV64.slot_four]
      bv_decide
    sign := by
      have spent := h.spent
      rw [decide_eq_false (by omega)] at spent
      by_contra! low
      rw [show (0 : Int) = (0 : BitVec 32).toInt from rfl, ← BitVec.slt_iff_toInt_lt, spent] at low
      exact absurd low nofun }

/-- The budget after a check of the signature `sig`. -/
def remaining (w : BitVec 32) (sig : List UInt8) : BitVec 32 := if sig = [] then w else w - 50

/-- The memory after the charge for the signature `sig`. An empty signature is
free. -/
def charged (m : Memory) (x : Word) (w : BitVec 32) (sig : List UInt8) : Memory :=
  if sig = [] then m else tallied m x (w - 50)

/-- The next check finds the budget that remains. -/
theorem Budget.charged {sig : List UInt8} (h : Budget p H a I m x w)
    (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Budget p H a I (charged m x w sig) x (remaining w sig) := by
  unfold Taproot.charged remaining
  split
  · exact h
  exact h.next (enough.resolve_left ‹_›)

/-- The remaining budget is the one of the Script interpreter. -/
theorem Budget.remaining_toInt {sig : List UInt8} (h : Budget p H a I m x w) :
    (remaining w sig).toInt = if sig = [] then w.toInt else w.toInt - 50 := by
  unfold remaining
  split
  · rfl
  have low := h.sign
  have high := w.toInt_lt
  rw [BitVec.toInt_sub, show (50 : BitVec 32).toInt = 50 by decide]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end BtcLean.Impl.ISA.Taproot
