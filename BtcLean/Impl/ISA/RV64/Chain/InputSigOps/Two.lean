import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Held

/-!
# The return of the blocks of Core's witness count for an input

`CountWitnessSigOps` returns the block of the script first, then the block of the
pushed data and last the block of the program.

Checked claims:

* `InputHeld.freed`: after the first return the function has its two vectors.
* `InputTwo.freed`: after the second return it has the vector for the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {b b' cell d s x : Word} {c c' n spent : Nat} {data program : List UInt8}
  {m heap out : Memory}

/-- The function has its two vectors. -/
structure InputTwo (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (spent : Nat) (program data : List UInt8) (b' : Word) (c' : Nat)
    (b : Word) (c : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r
  /-- The frame. -/
  saved : InputSaved p lib cell r heap
  /-- The vector for the program. -/
  held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent program b' c' heap
  /-- The vector for the pushed data. -/
  pushed : ByteVector p H (r 2 - 160#64) data b c heap
  /-- Its block was not in use at the start. -/
  fresh : Unused H m (b, c)
  /-- The block of the program is apart from the block of the data. -/
  offBlock : Apart (b', c') (b, c)

/-- The return of the script. -/
theorem InputHeld.freed {q : Nat → Word}
    (h : InputHeld p lib H cell r m spent program data b' c' b c d u heap)
    (long : 28 < data.length) (release : H.Release [(r 2 - 4304#64, 4096)] heap out d data.length)
    (still : Frozen p heap out) (q2 : q 2 = r 2 - 208#64) (q18 : q 18 = cell)
    (kept : Keeps [3, 4, 26, 27] q r) :
    InputTwo p lib H cell r m spent program data b' c' b c q out := by
  have taken := h.place.taken
  have mine := h.held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have fresh : Unused H m (d, data.length) := by
    rcases h.place.place with ⟨le, _⟩ | ⟨_, _, _, _, fresh⟩
    · omega
    · exact fresh
  have low : Part (r 2 - 4304#64, 4096) (r 2 - 4416#64, 4416) := by region
  have gone := Since.release release
  have off {x : Word} {k : Nat} (part : Part (x, k) (r 2 - 4416#64, 4416)) :
      Apart (d, data.length) (x, k) := (fresh.apart (a := r 2 - 4416#64) taken).mono_right part
  have offLow : Apart (r 2 - 4304#64, 4096) (b, c) :=
    ((h.fresh.apart (a := r 2 - 4416#64) taken).mono_right low).symm
  exact {
    u2 := q2
    u18 := q18
    kept := kept
    saved := h.saved.copied still (keeps_copy gone.keeps (taken_part mine (by region))
      (by simpa using ⟨off (by region), by region⟩))
    held := h.held.after gone still taken (by region)
      (by simpa using ⟨by omega, fresh, h.offPlace.symm⟩) (by simpa using .inl ⟨low, by region⟩)
    pushed := h.pushed.past gone (taken_part mine (by region))
      (by simpa using ⟨off (by region), by region⟩) (by simpa using ⟨h.offData, offLow⟩)
      (by simpa using by omega)
    fresh := h.fresh
    offBlock := h.offBlock }

/-- The script has no block. -/
theorem InputHeld.two {q : Nat → Word}
    (h : InputHeld p lib H cell r m spent program data b' c' b c d u heap)
    (q2 : q 2 = r 2 - 208#64) (q18 : q 18 = cell) (kept : Keeps [3, 4, 26, 27] q r) :
    InputTwo p lib H cell r m spent program data b' c' b c q heap :=
  ⟨q2, q18, kept, h.saved, h.held, h.pushed, h.fresh, h.offBlock⟩

/-- The return of the pushed data. -/
theorem InputTwo.freed (h : InputTwo p lib H cell r m spent program data b' c' b c u heap)
    (taken : H.Owned m (r 2 - 4416#64) 4416) (pos : 0 < c)
    (release : H.Release [(r 2 - 4304#64, 4096)] heap out b c) (still : Frozen p heap out) :
    InputSaved p lib cell r out ∧
      HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent program b' c' out := by
  have mine := h.held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have low : Part (r 2 - 4304#64, 4096) (r 2 - 4416#64, 4416) := by region
  have gone := Since.release release
  have off {x : Word} {k : Nat} (part : Part (x, k) (r 2 - 4416#64, 4416)) :
      Apart (b, c) (x, k) := (h.fresh.apart (a := r 2 - 4416#64) taken).mono_right part
  exact ⟨h.saved.copied still (keeps_copy gone.keeps (taken_part mine (by region))
    (by simpa using ⟨off (by region), by region⟩)), h.held.after gone still taken (by region)
    (by simpa using ⟨pos, h.fresh, h.offBlock.symm⟩) (by simpa using .inl ⟨low, by region⟩)⟩

end BtcLean.Impl.ISA.RV64.Chain
