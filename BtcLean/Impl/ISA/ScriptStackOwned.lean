import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.StackPush

/-!
  # The memory of a btcd script stack

  btcd keeps the data stack and the alternate stack in the same Go type. The
  object starts with a slice header, and the slice is an array of slice
  records, one for each item. The array has spare slots, so a push does not
  move it. This module states which parts of the object a routine may write.

  Checked claims:
  * The object stays available to a routine during its steps and to its callees.
  * The header and the blocks of slots do not overlap.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A routine may change the length and the array of the stack. It may also
store the address and the size of the array, but only the same values, because
other code relies on them. -/
structure Owned (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (stk main : Word) (slots : Nat) (m : Memory) : Prop where
  /-- The address and the size of the array. -/
  fixed : Source p H a m stk 8 ∧ Source p H a m (stk + 16) 8
  /-- The whole header can be written. -/
  write : Span p.writable stk 24
  /-- The number of items. -/
  count : GoOwned p H a I (stk + 8) 8 m
  /-- The array. -/
  array : GoOwned p H a I main (24 * slots) m
  /-- The header lies outside the array. -/
  apart : DisjointRead stk 24 main (24 * slots)
  /-- Both are aligned. -/
  lined : stk.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The length of the stack is a signed 32-bit number. -/
  small : slots < 2 ^ 31

/-- The memory that a stack routine may change. -/
def ranges (stk main : Word) (slots : Nat) : List (Word × Nat) :=
  [(stk + 8, 8), (main, 24 * slots)]

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop}
  {start m heap : Memory} {stk main g sp : Word} {slots d e k n top cost : Nat}
  {rs : List (Word × Nat)}

/-- The part of an effect that does not mention the runtime's assertion cache. -/
theorem _root_.BtcLean.Impl.ISA.GoEffect.spent {C : GoAssert}
    (e : GoEffect p C H sp rs cost m heap) : GoSpent H sp rs cost m heap := ⟨e.grown, e.kept⟩

/-- A later slot. -/
theorem slot_add (main : Word) (d i : Nat) : slot main d + word (24 * i) = slot main (d + i) := by
  rw [slot, slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.mul_add]

/-- The array starts with the slot zero. -/
theorem slot_zero (main : Word) : slot main 0 = main := BitVec.add_zero main

/-- Two parts of one small object do not overlap. -/
theorem parts_apart (b : Word) {i j : Nat} (order : i + n ≤ j ∨ j + k ≤ i)
    (small : i + n < 2 ^ 63 ∧ j + k < 2 ^ 63) : DisjointRead (b + word j) k (b + word i) n := by
  intro x hx
  rw [word, word, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A part of an object that a routine may write. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.piece {o : Word} (h : GoOwned p H a I o n m) (off k : Nat)
    (fits : off + k ≤ n) : GoOwned p H a I (o + word off) k m where
  read := h.read.field off k fits
  write := h.write.field off k fits
  safe := h.safe.field off k fits
  off := h.off.field off k fits
  apart := fun x mem => by
    have far := h.apart x mem
    have one : DisjointRead o n x 1 := fun j hj => by
      obtain rfl : j = 0 := by omega
      rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]
    simpa using one.storeField off k fits 0 Nat.one_pos

namespace Owned

/-- The object after some steps. -/
theorem after (h : Owned p H a I stk main slots m) (e : H.Grown cost m heap) :
    Owned p H a I stk main slots heap :=
  have still {b : Word} {k : Nat} (h : Source p H a m b k) : Source p H a heap b k :=
    ⟨h.1, h.2.1.mono fun _ s => s.grown e, h.2.2⟩
  { h with
    fixed := ⟨still h.fixed.1, still h.fixed.2⟩
    count := h.count.after e
    array := h.array.after e }

/-- The object as seen by a callee. -/
theorem callee (h : Owned p H a I stk main slots m) (f : GoFrame p H a g J start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Owned p H (a.callee k d top) I stk main slots m :=
  { h with
    fixed := ⟨h.fixed.1.callee f.held deep fits, h.fixed.2.callee f.held deep fits⟩
    count := h.count.callee f deep fits
    array := h.array.callee f deep fits }

/-- A block of slots. -/
theorem block (h : Owned p H a I stk main slots m) (d k : Nat) (fits : d + k ≤ slots) :
    GoOwned p H a I (slot main d) (24 * k) m := h.array.piece (24 * d) (24 * k) (by omega)

/-- One slot. -/
theorem slot (h : Owned p H a I stk main slots m) (fits : d < slots) :
    GoOwned p H a I (slot main d) 24 m := h.block d 1 fits

/-- The header misses every block of slots. -/
theorem away (h : Owned p H a I stk main slots m) (d k : Nat) (fits : d + k ≤ slots) :
    DisjointRead stk 24 (StackPush.slot main d) (24 * k) :=
  h.apart.field (24 * d) (24 * k) (by omega)

/-- The whole header can be read, and the runtime leaves it alone. -/
theorem source (h : Owned p H a I stk main slots m) : Source p H a m stk 24 := by
  have join {P : Word → Prop} (one : Span P stk 8) (two : Span P (stk + 8) 8)
      (three : Span P (stk + 16) 8) : Span P stk 24 := by
    refine ⟨h.write.1, fun i hi => ?_⟩
    have part (off : Nat) {P : Word → Prop} (span : Span P (stk + BitVec.ofNat 64 off) 8)
        (low : off ≤ i) (high : i < off + 8) : P (stk + BitVec.ofNat 64 i) := by
      have byte := span.2 (i - off) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at byte
    rcases Nat.lt_or_ge i 8 with low | low
    · exact one.2 i low
    rcases Nat.lt_or_ge i 16 with mid | mid
    · exact part 8 two low (by omega)
    exact part 16 three mid (by omega)
  exact ⟨join h.fixed.1.1 h.count.read h.fixed.2.1,
    join h.fixed.1.2.1 h.count.safe h.fixed.2.2.1, join h.fixed.1.2.2 h.count.off h.fixed.2.2.2⟩

end Owned

/-- Two blocks of slots do not overlap. -/
theorem blocks_apart (h : Owned p H a I stk main slots m) {i j : Nat} (order : d + j ≤ e)
    (fits : e + i ≤ slots) : DisjointRead (slot main e) (24 * i) (slot main d) (24 * j) := by
  have small := h.small
  exact parts_apart main (.inl (by omega)) (by omega)

end BtcLean.Impl.ISA.ScriptStack
