import BtcLean.Impl.ISA.X86.Chain.BuiltPush
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Saved

/-!
# The blocks of Core's witness count for an input on x86-64

At the end `CountWitnessSigOps` may have three blocks: the program, the data of the
last push and the bytes of the script that it built from them.

Checked claims:

* `InputHeld.past`: a call that only changes the stack below the frame keeps all
  of them.
* `InputHeld.below`: so do stores to that stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since Unused changes_frozen changes_parts taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs x : Word}
  {r : Nat → Word} {b b' d : Word} {c c' n spent : Nat} {program data : List UInt8}
  {m heap out : Memory}

/-- The function has its two vectors and the script that it built. -/
structure InputHeld (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) (spent : Nat) (program data : List UInt8) (b' : Word) (c' : Nat) (b : Word)
    (c : Nat) (d : Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InputSaved p fs r m heap
  /-- The vector for the program. -/
  held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent program b' c' heap
  /-- The vector for the pushed data and the place of the script. -/
  push : BuiltPush p H (r 4 - 4392#64, 4392) (r 4 - 136#64) (r 4 - 104#64) m spent data b c d heap
  /-- The size field of the script. -/
  size : readLE heap (r 4 - 76#64) 4 =
    BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29)
  /-- The block of the program is apart from the block of the data. -/
  offBlock : Apart (b', c') (b, c)
  /-- It is apart from the script. -/
  offPlace : Apart (b', c') (d, data.length)

/-- A call that changes the stack below the frame and that may leave new blocks. -/
theorem InputHeld.past {T : List (Word × Nat)} {k : Nat}
    (h : InputHeld p H fs r m spent program data b' c' b c d heap) (host : Host p lib fs)
    (taken : H.Owned m (r 4 - 4392#64) 4400) (step : Since H [] T k heap out)
    (still : Frozen (user p) heap out) (parts : ∀ q ∈ T, Part q (r 4 - 4392#64, 4208)) :
    InputHeld p H fs r m (spent + k) program data b' c' b c d out := by
  obtain ⟨saved, held, push, size, offBlock, offPlace⟩ := h
  have low : Part (r 4 - 4392#64, 4208) (r 4 - 4392#64, 4392) := by region
  have gap : Apart (r 4 - 4392#64, 4208) (r 4 - 184#64, 192) := by region
  have off (q : Word × Nat) (mem : q ∈ T) {y : Word × Nat} (inside : Part y (r 4 - 184#64, 192)) :
      Apart q y := (gap.mono (parts q mem)).mono_right inside
  have now := held.since.owned taken
  have := step.copy (a := r 4 - 76#64) (n := 4) (taken_part now (by region)) fun q mem =>
    off q mem (by region)
  exact ⟨saved.gone host still step (taken_part now (by region)) fun q mem =>
      off q mem (by region),
    held.after step still push.place.taken (by region) (by simp) fun q mem =>
      .inl ⟨(parts q mem).trans low, off q mem (by region)⟩,
    push.past step still (by region) fun q mem => ⟨(parts q mem).trans low,
      off q mem (by region), off q mem (by region)⟩,
    by x_fact, offBlock, offPlace⟩

/-- Stores to the stack below the frame. -/
theorem InputHeld.below (h : InputHeld p H fs r m spent program data b' c' b c d heap)
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (taken : H.Owned m (r 4 - 4392#64) 4400)
    (changes : Changes [(x, n)] heap out) (part : Part (x, n) (r 4 - 4392#64, 4208)) :
    InputHeld p H fs r m spent program data b' c' b c d out := by
  have changes := changes_parts (qs := [(r 4 - 4392#64, 4208)]) changes (by simpa using part)
  exact h.past host taken (Since.changes changes
    (by simpa using taken_part (h.held.since.owned taken) (by region)))
    (changes_frozen (p := user p) changes (by simpa using by region)) (by simp [Part.refl])

end BtcLean.Impl.ISA.X86.Chain
