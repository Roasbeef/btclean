import BtcLean.Impl.ISA.GoEffect

/-!
  # Giving an object back to a Go pool

  btcd keeps small buffers in a channel. A serializer takes one, writes to it
  and gives it back. While a buffer waits in the channel, no code uses it.
  This module describes the last step. It is the only one after which some
  bytes are no longer in use.

  Checked claims:
  * A routine that takes an unused object and gives it back at the end has an
    ordinary effect on memory.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The effect of some steps that give back the object of `n` bytes at `o`.
Apart from this object and the listed ranges, only bytes change that the
runtime may change. -/
structure GoGift (p : Permissions) (C : GoAssert) (H : GoHeap) (sp o : Word) (n : Nat)
    (rs : List (Word × Nat)) (cost : Nat) (m heap : Memory) : Prop where
  /-- All other bytes in use stay in use. -/
  live : ∀ x, H.live m x → n ≤ (x - o).toNat → H.live heap x
  /-- The room shrinks by at most the cost. -/
  room : H.room m ≤ H.room heap + cost
  /-- Safe bytes outside the object and the ranges keep their values. -/
  kept : ∀ x, H.Safe sp m x → n ≤ (x - o).toNat → Outside rs x → heap x = m x
  /-- Method tables stay in place. -/
  tables : ∀ tab, C.Table p H m tab → C.Table p H heap tab
  /-- The assertion cache stays valid. -/
  cached : C.Cached p H m → C.Cached p H heap

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {sp sp' o : Word} {n cost next : Nat}
  {rs qs : List (Word × Nat)} {m heap out : Memory}

/-- An ordinary step before the gift. -/
theorem GoGift.after (h : GoEffect p C H sp rs cost m heap)
    (k : GoGift p C H sp o n rs next heap out) : GoGift p C H sp o n rs (cost + next) m out where
  live x l off := k.live x (h.grown.live x l) off
  room := by have := h.grown.room; have := k.room; omega
  kept x safe off away :=
    (k.kept x (safe.grown h.grown) off away).trans (h.kept x safe away)
  tables tab t := k.tables tab (h.tables tab t)
  cached c := k.cached (h.cached c)

/-- The same steps seen from a higher stack pointer, with other ranges that
cover the old ones. -/
theorem GoGift.wider (h : GoGift p C H sp' o n rs cost m heap) (le : sp'.toNat ≤ sp.toNat)
    (cover : ∀ x, H.Safe sp m x → Outside qs x → Outside rs x) :
    GoGift p C H sp o n qs cost m heap :=
  { h with kept := fun x safe off away => h.kept x (safe.deeper le) off (cover x safe away) }

/-- Larger ranges are also a bound. -/
theorem GoGift.mono (h : GoGift p C H sp o n rs cost m heap)
    (sub : ∀ r ∈ rs, ∃ q ∈ qs, Inside r q) : GoGift p C H sp o n qs cost m heap :=
  h.wider le_rfl fun x _ off r mem => by
    obtain ⟨q, one, inner⟩ := sub r mem
    exact inner.outside (off q one)

/-- The object was not in use at the start, so the gift is not visible. -/
theorem GoEffect.release (h : GoEffect p C H sp rs cost m heap)
    (free : ∀ i, i < n → ¬H.live m (o + word i)) (k : GoGift p C H sp o n rs next heap out) :
    GoEffect p C H sp rs (cost + next) m out := by
  have away {x : Word} (l : H.live m x) : n ≤ (x - o).toNat := by
    by_contra! inside
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at bad
    exact bad l
  exact {
    grown := {
      live := fun x l => k.live x (h.grown.live x l) (away l)
      room := by have := h.grown.room; have := k.room; omega }
    kept := fun x safe off =>
      (k.kept x (safe.grown h.grown) (away safe.live) off).trans (h.kept x safe off)
    tables := fun tab t => k.tables tab (h.tables tab t)
    cached := fun c => k.cached (h.cached c) }

end BtcLean.Impl.ISA
