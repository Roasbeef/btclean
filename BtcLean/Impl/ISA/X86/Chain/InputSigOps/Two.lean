import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Held

/-!
# The return of the blocks of Core's witness count for an input on x86-64

`CountWitnessSigOps` returns the block of the script first, then the block of the
pushed data and last the block of the program.

Checked claims:

* `InputTwo.below`: stores to the stack below the frame keep both vectors.
* `InputHeld.freed`: after the first return the function has its two vectors.
* `InputTwo.freed`: after the second return it has the vector for the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since Unused taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs x : Word}
  {r : Nat → Word} {b b' d : Word} {c c' n spent : Nat} {program data : List UInt8}
  {m heap out : Memory}

/-- The function has its two vectors. -/
structure InputTwo (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) (spent : Nat) (program data : List UInt8) (b' : Word) (c' : Nat) (b : Word)
    (c : Nat) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InputSaved p fs r m heap
  /-- The vector for the program. -/
  held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent program b' c' heap
  /-- The vector for the pushed data. -/
  pushed : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 136#64) m spent data b c heap
  /-- The block of the program is apart from the block of the data. -/
  offBlock : Apart (b', c') (b, c)

/-- Stores to the stack below the frame. -/
theorem InputTwo.below (h : InputTwo p H fs r m spent program data b' c' b c heap)
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (taken : H.Owned m (r 4 - 4392#64) 4392)
    (changes : Changes [(x, n)] heap out) (part : Part (x, n) (r 4 - 4392#64, 4208)) :
    InputTwo p H fs r m spent program data b' c' b c out := by
  obtain ⟨saved, held, pushed, offBlock⟩ := h
  exact ⟨(input_below host stack taken (by region) saved held changes part).1,
    (input_below host stack taken (by region) saved held changes part).2,
    (input_below host stack taken (by region) saved pushed changes part).2, offBlock⟩

/-- The script has no block. -/
theorem InputHeld.two (h : InputHeld p H fs r m spent program data b' c' b c d heap) :
    InputTwo p H fs r m spent program data b' c' b c heap :=
  ⟨h.saved, h.held, h.push.held, h.offBlock⟩

/-- The return of the script. -/
theorem InputHeld.freed (h : InputHeld p H fs r m spent program data b' c' b c d heap)
    (host : Host p lib fs) (taken : H.Owned m (r 4 - 4392#64) 4400) (long : 28 < data.length)
    (release : H.Release [(r 4 - 4288#64, 4096)] heap out d data.length)
    (still : Frozen (user p) heap out) : InputTwo p H fs r m spent program data b' c' b c out := by
  obtain ⟨saved, held, push, size, offBlock, offPlace⟩ := h
  have mine := push.place.taken
  have fresh : Unused H m (d, data.length) := by
    rcases push.place.place with ⟨le, _⟩ | ⟨_, _, _, _, fresh⟩
    · omega
    · exact fresh
  have low : Part (r 4 - 4288#64, 4096) (r 4 - 4392#64, 4392) := by region
  have gone := Since.release release
  exact ⟨saved.gone host still gone (taken_part (held.since.owned taken) (by region))
      (by simpa using ⟨(fresh.apart taken).mono_right (by region), by region⟩),
    held.after gone still mine (by region) (by simpa using ⟨by omega, fresh, offPlace.symm⟩)
      (by simpa using .inl ⟨low, by region⟩),
    push.held.after gone still mine (by region) (by simpa using ⟨by omega, fresh, push.off⟩)
      (by simpa using .inl ⟨low, by region⟩), offBlock⟩

/-- The return of the pushed data. -/
theorem InputTwo.freed (h : InputTwo p H fs r m spent program data b' c' b c heap)
    (host : Host p lib fs) (taken : H.Owned m (r 4 - 4392#64) 4400) (pos : 0 < c)
    (release : H.Release [(r 4 - 4288#64, 4096)] heap out b c)
    (still : Frozen (user p) heap out) : InputSaved p fs r m out ∧
      HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent program b' c' out := by
  obtain ⟨saved, held, pushed, offBlock⟩ := h
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have low : Part (r 4 - 4288#64, 4096) (r 4 - 4392#64, 4392) := by region
  have gone := Since.release release
  exact ⟨saved.gone host still gone (taken_part (held.since.owned taken) (by region))
      (by simpa using ⟨(pushed.away taken).mono_right (by region), by region⟩),
    held.after gone still mine (by region) (by simpa using ⟨pos, pushed.fresh, offBlock.symm⟩)
      (by simpa using .inl ⟨low, by region⟩)⟩

end BtcLean.Impl.ISA.X86.Chain
