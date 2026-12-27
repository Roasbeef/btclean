import BtcLean.Impl.ISA.RV64.Parse.InputLayout
import BtcLean.Impl.ISA.X86.Parse.InputRegs
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # The middle of a round of the input reader on x86-64

  Checked claims:
  * `InputMid.next`: the facts survive a step that changes only the stream, the
    new record and the used stack.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The facts between two fields of the input at `e`. The round started in the
memory `heap`, and the stream has the bytes `rest` left. -/
structure InputMid (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (heap : Memory) (c : Nat)
    (rest : List UInt8) (u : Nat → Word) (m : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v m
  /-- The registers. -/
  regs : InputRegs r h n goal u
  /-- The end of the record. -/
  u14 : u 14 = e + 104#64
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest m
  /-- The argument. -/
  pair : PairAt (user p) H (r 7) a m
  /-- What has changed. -/
  step : Since H [] [(a, 32), (h + 8#64, 8), (e, 104), (r 4 - 4504#64, 4440)] c heap m
  /-- The vector ends behind the record. -/
  last : readLE m (h + 8#64) 8 = e + 104#64

/-- What the parts of a round may change: the stream, the record and the stack. -/
abbrev inputParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e, 104), (r 4 - 4504#64, 4440)]

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b h e : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)} {l : Word}

/-- One more part. -/
theorem InputMid.next (s : InputMid p lib H fs kind v r a b h e size n goal heap c rest u m)
    (site : ReaderSite p r l a b h size 4504 4512 24)
    (spot : RowSpot H r a b h size 4504 4512 104 e heap)
    (headerTaken : H.Owned heap h 24)
    (step : Since H [] S d m out) (inside : Covered S (inputParts r a e))
    (env : ParseHost p lib H fs kind v out) (feed : StreamAt (user p) H a b size rest' out)
    (regs : InputRegs r h n goal w) (w14 : w 14 = e + 104#64) :
    InputMid p lib H fs kind v r a b h e size n goal heap (c + d) rest' w out := by
  have ⟨_, _, _, _, pair, old, last⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have step' : Since H [] (inputParts r a e) d m out := step.parts inside
  have first := step'.copy (old.owned (taken_part headerTaken (b := h + 8#64) (k := 8) (by region)))
    (by simpa using ⟨by region, by region, by region⟩)
  exact ⟨env, regs, w14, feed, pair.since step' (by simpa using ⟨by region, by region,
    by region⟩), old.inside step' (by simpa [Covered] using ⟨.inl .refl,
      .inr (.inr (.inl .refl)), .inr (.inr (.inr .refl))⟩), by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
