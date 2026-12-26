import BtcLean.Impl.ISA.X86.ExecuteReadyHandle
import BtcLean.Impl.ISA.X86.PayToHashFar

/-!
  # The items of the main stack during a P2SH spend on x86-64

  Checked claims:
  * An item stays on the stack as long as its header and the inputs keep their
    values.
  * An item is an operand of the opcode routines and of the ends of scripts.
  * A data push adds one item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World PushItem Around loopArea)

variable {p : Permissions} {H : GoHeap} {vm main b dst x : Word} {a : StackArea} {i j n cost : Nat}
  {I J : Word → Prop} {m heap : Memory} {bytes : List UInt8} {xs ys : List (List UInt8)}

/-- The slice header number `i` of the array at `b` names these bytes, and they
are inputs. -/
def Held (p : Permissions) (I : Word → Prop) (b : Word) (m : Memory) (i : Nat)
    (bytes : List UInt8) : Prop :=
  ∃ ptr room, SliceAt m (b + word (24 * i)) ptr (word bytes.length) room ∧
    (bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63) ∧ Span p.readable ptr bytes.length ∧
    Span I ptr bytes.length ∧ Stored ptr bytes m

/-- The array at `b` starts with the headers of these items. -/
def Stack (p : Permissions) (I : Word → Prop) (b : Word) (xs : List (List UInt8)) (m : Memory) :
    Prop :=
  ∀ i (h : i < xs.length), Held p I b m i xs[i]

/-- The item stays in place. -/
theorem Held.after (h : Held p I b m i bytes) (more : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) (slots : Same heap m b n) (fits : 24 * i + 24 ≤ n) :
    Held p J b heap i bytes := by
  obtain ⟨ptr, room, header, cap, read, span, stored⟩ := h
  exact ⟨ptr, room, slots.header fits header, cap, read, span.mono more,
    fun j hj => (same _ (span.2 j hj)).trans (stored j hj)⟩

/-- The stack stays in place. -/
theorem Stack.after (h : Stack p I b xs m) (more : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) (slots : Same heap m b (24 * xs.length)) :
    Stack p J b xs heap := fun i hi => (h i hi).after more same slots (by omega)

/-- The lower items alone. -/
theorem Stack.take (h : Stack p I b xs m) (k : Nat) : Stack p I b (xs.take k) m := by
  intro i hi
  have small := hi
  rw [List.length_take] at small
  rw [List.getElem_take]
  exact h i (by omega)

/-- One more item. -/
theorem Stack.push (h : Stack p I b xs m) (item : Held p I b m xs.length bytes) :
    Stack p I b (xs ++ [bytes]) m := by
  intro i hi
  by_cases below : i < xs.length
  · rw [List.getElem_append_left below]
    exact h i below
  have last : i = xs.length := by
    simp only [List.length_append, List.length_singleton] at hi
    omega
  subst last
  simpa using item

/-- The items without the upper ones. -/
theorem Stack.left (h : Stack p I b (xs ++ ys) m) : Stack p I b xs m := by
  simpa using h.take xs.length

/-- The top item. -/
theorem Stack.top (h : Stack p I b (xs ++ [bytes]) m) : Held p I b m xs.length bytes := by
  simpa using h xs.length (by simp)

/-- A copy of the headers holds the same items. -/
theorem Stack.copied (h : Stack p I b xs m) (more : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) (copy : ∀ i < xs.length, Copied heap m dst b i) :
    Stack p J dst xs heap := by
  intro i hi
  obtain ⟨ptr, room, header, cap, read, span, stored⟩ := h i hi
  obtain ⟨one, two, three⟩ := copy i hi
  obtain ⟨h1, h2, h3⟩ := header
  have front : readLE m (b + word (24 * i)) 8 = ptr := by simpa using h1
  exact ⟨ptr, room, ⟨one.trans front, two.trans h2, three.trans h3⟩, cap, read,
    span.mono more, fun j hj => (same _ (span.2 j hj)).trans (stored j hj)⟩

/-- The inputs lie outside an object. -/
theorem owned_input {o : Word} (own : GoOwned p H a I o n m) (span : Span I b j) :
    DisjointRead o n b j := fun i hi => own.apart _ (span.2 i hi)

/-- The item as an operand. -/
theorem Held.item {g : Word} (h : Held p I main m i bytes) (f : GoFrame p H a g I m m)
    (engine : GoOwned p H a I vm 440 m) (items : GoOwned p H a I main (24 * 1003) m)
    (apart : DisjointRead main (24 * 1003) vm 440) (few : i < 1003) :
    ∃ ptr room, ItemAt p H a vm m (main + word (24 * i)) ptr room bytes ∧
      Span I ptr bytes.length := by
  obtain ⟨ptr, room, header, cap, read, span, stored⟩ := h
  exact ⟨ptr, room, ⟨.owned (part_owned items (24 * i) 24 (by omega)),
    (apart.flip.field (24 * i) 24 (by omega)).storeField 296 8 (by decide), header, cap,
    .input f read span, stored, (owned_input engine span).storeField 296 8 (by decide)⟩, span⟩

end BtcLean.Impl.ISA.X86.PayToHash
