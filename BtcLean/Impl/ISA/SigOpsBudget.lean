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
  * The lower count is the stored one, and its sign tells whether 50 was too much.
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
  /-- It is no record of the runtime. -/
  plain : Span (fun y => ¬H.records y) (x + 60) 4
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

/-- The store changes only the budget. -/
theorem Budget.effect (h : Budget p H a I m x w) :
    GoEffect p C H a.sp [(x + 60, 4)] 0 m (tallied m x v) :=
  .changes (.store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _)
    fun _ mem => outside_of_avoids h.plain mem

/-- The store keeps the inputs and the known words of the frame. The new memory
is the reference for later changes. -/
theorem Budget.locals (h : Budget p H a I m x w)
    (k : GoLocals C p H a g I start first area l cost m) :
    GoLocals C p H a g I start (tallied m x v) area l 0 (tallied m x v) where
  frame := k.frame.after (C := C) h.effect fun _ mem => outside_of_avoids h.apart mem
  effect := .refl
  holds q mem := by
    refine ((h.effect (C := C)).read (k.frame.slot (k.inside q mem)) fun r one => ?_).trans
      (k.holds q mem)
    obtain rfl := List.mem_singleton.mp one
    exact (k.frame.held.apart h.off (k.inside q mem)).flip
  inside := k.inside
  cached := (h.effect (C := C) (v := v)).cached k.cached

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
    value := by
      rw [tallied, RV64.slot_four]
      bv_decide
    sign := by
      have spent := h.spent
      rw [decide_eq_false (by omega)] at spent
      by_contra! low
      rw [show (0 : Int) = (0 : BitVec 32).toInt from rfl, ← BitVec.slt_iff_toInt_lt, spent] at low
      exact absurd low nofun }

end BtcLean.Impl.ISA.Taproot
