import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# The place for the bytes of a script on the stack

Core builds a script in three steps. It gets a place for the bytes, copies them
and calls a function. The place is inside the script object, or it is a new
block of `malloc`. This module states what the place is and what it is apart
from, for a function with the stack `S` that started with the memory `m`.

Checked claims:

* `TempPlace.inline`, `TempPlace.block`: the two kinds of places.
* `TempPlace.off`: the place is apart from other parts of the stack.
* `TempPlace.after`, `TempPlace.fill`: it survives steps that keep the pointer
  and the copy of the bytes.
* `TempPlace.script`: with the bytes and the size field it is a script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {T U V : List (Word × Nat)}
  {a d x : Word} {n k c e : Nat} {data : List UInt8} {m mid out heap : Memory}

/-- The place `d` for `n` bytes of the script object at `a`. -/
structure TempPlace (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (m : Memory)
    (a : Word) (n : Nat) (d : Word) (heap : Memory) : Prop where
  /-- The object is a part of the stack. -/
  inside : Part (a, 32) S
  /-- The stack was in use from the start. -/
  taken : H.Owned m S.1 S.2
  /-- The program may use the place. -/
  own : Owned p.readable p.writable 1 (d, n)
  /-- It does not wrap around the address space. -/
  wrap : d.toNat + n < 2 ^ 64
  /-- The place is in the object, or it is a new block. -/
  place : (n ≤ 28 ∧ d = a) ∨ 28 < n ∧ d ≠ 0#64 ∧ readLE heap a 8 = d ∧ H.block heap d n ∧
    Unused H m (d, n)

/-- A few bytes have their place inside the object. -/
theorem TempPlace.inline (object : Owned p.readable p.writable 8 (a, 32)) (short : n ≤ 28)
    (inside : Part (a, 32) S) (taken : H.Owned m S.1 S.2) : TempPlace p H S m a n a heap := by
  have own := owned_slice object (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at own
  have room : a.toNat + 32 ≤ 2 ^ 64 := object.read.1
  exact ⟨inside, taken, own, by omega, .inl ⟨short, rfl⟩⟩

/-- More bytes have a new block. -/
theorem TempPlace.block (grant : H.Grant T mid out n d) (since : Since H [] U c m mid)
    (long : 28 < n) (inside : Part (a, 32) S) (taken : H.Owned m S.1 S.2)
    (step : Since H [] V e out heap) (ptr : readLE heap a 8 = d) :
    TempPlace p H S m a n d heap :=
  ⟨inside, taken, ⟨⟨Nat.mod_one _, ⟨grant.fits.le, fun i lt =>
    (H.usable mid _ (grant.fresh i lt)).1⟩⟩, ⟨grant.fits.le, fun i lt =>
      (H.usable mid _ (grant.fresh i lt)).2⟩⟩, grant.fits, .inr ⟨long, grant.nonzero, ptr,
    step.blocks _ _ (by omega) grant.nonzero grant.live (by simp),
    (unused_grant grant).since since⟩⟩

/-- The place is apart from a part of the stack behind the first bytes of the
object. -/
theorem TempPlace.off (h : TempPlace p H S m a n d heap) (part : Part (x, k) S)
    (gap : Apart (a, 28) (x, k)) : Apart (d, n) (x, k) := by
  rcases h.place with ⟨le, rfl⟩ | ⟨_, _, _, _, fresh⟩
  · exact (gap.symm.mono_right (.head le)).symm
  · exact (fresh.apart (a := S.1) (n := S.2) h.taken).mono_right part

/-- The place is in use. -/
theorem TempPlace.used (h : TempPlace p H S m a n d heap) (since : Since H [] U c m heap) :
    H.Owned heap d n := by
  rcases h.place with ⟨le, rfl⟩ | ⟨_, _, _, live, _⟩
  · exact taken_part (since.owned h.taken) ((Part.head (by omega)).trans h.inside)
  · exact Heap.block_owned live

/-- The place is a part of the stack or a new block. -/
theorem TempPlace.part (h : TempPlace p H S m a n d heap) :
    Part (d, n) S ∨ Unused H m (d, n) :=
  h.place.imp (fun ⟨le, eq⟩ => eq ▸ (Part.head (by omega)).trans h.inside) fun h => h.2.2.2.2

/-- The place survives steps that keep the pointer in the object. -/
theorem TempPlace.after (h : TempPlace p H S m a n d heap) (step : Since H [] T c heap out)
    (ptr : 28 < n → readLE out a 8 = readLE heap a 8) : TempPlace p H S m a n d out := by
  refine { h with place := h.place.imp id fun ⟨long, valid, at_, live, fresh⟩ =>
    ⟨long, valid, (ptr long).trans at_, ?_, fresh⟩ }
  exact step.blocks _ _ (by omega) valid live (by simp)

/-- The place survives the copy of the bytes. -/
theorem TempPlace.fill (h : TempPlace p H S m a n d heap) (since : Since H [] U c m heap)
    (stores : Changes [(d, n)] heap out) : TempPlace p H S m a n d out := by
  refine h.after (Since.changes stores (by simpa using h.used since)) fun long => ?_
  rcases h.place with ⟨le, _⟩ | ⟨_, _, _, _, fresh⟩
  · omega
  · have := changes_copy stores (a := a) (n := 8) (by
      simpa using (fresh.apart (a := S.1) (n := S.2) h.taken).mono_right
        ((Part.head (by decide)).trans h.inside))
    rv_fact

/-- The object with the bytes and the size field is a script. -/
theorem TempPlace.script (h : TempPlace p H S m a data.length d heap)
    (size : readLE heap (a + 28#64) 4 =
      BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29))
    (same : Spells d data heap) : TempScript p H a data d heap :=
  ⟨size, h.place.imp id fun ⟨long, _, at_, live, _⟩ => ⟨long, at_, h.own, live⟩, h.wrap, same⟩

end BtcLean.Impl.ISA.RV64.Chain
