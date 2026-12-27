import BtcLean.Impl.ISA.RV64.Parse.InputRegs
import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # The middle of a round of the input reader on RV64

  Checked claims:
  * `InputMid.next`: the facts survive a step that changes only the stream, the
    new record and the used stack.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The facts between two fields of the input at `e`. The round started in the
memory `heap`, and the stream has the bytes `rest` left. The number of inputs is
on the stack. -/
structure InputMid (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (heap : Memory) (c : Nat)
    (rest : List UInt8) (u : Nat → Word) (m : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H cell kind v m
  /-- The registers. -/
  regs : InputRegs r h goal u
  /-- The end of the record. -/
  u25 : u 25 = e + 104#64
  /-- The stream. -/
  feed : StreamAt p H a b size rest m
  /-- The argument. -/
  pair : PairAt p H (r 10) a m
  /-- What has changed. -/
  step : Since H [] [(a, 32), (h + 8#64, 8), (e, 104), (r 2 - 4624#64, 4504)] c heap m
  /-- The vector ends behind the record. -/
  last : readLE m (h + 8#64) 8 = e + 104#64
  /-- The number of inputs. -/
  count : readLE m (r 2 - 152#64) 8 = BitVec.ofNat 64 n

/-- What the parts of a round may change: the stream, the record and the stack
without the number of inputs. -/
abbrev inputParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e, 104), (r 2 - 4624#64, 4472), (r 2 - 144#64, 8)]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)}

/-- One more part. -/
theorem InputMid.next (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (site : ReaderSite p r a b h size 4624 24) (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (step : Since H [] S d m out) (inside : Covered S (inputParts r a e))
    (env : ParseHost p lib H cell kind v out) (feed : StreamAt p H a b size rest' out)
    (regs : InputRegs r h goal w) (w25 : w 25 = e + 104#64) :
    InputMid p lib H cell kind v r a b h e size n goal heap (c + d) rest' w out := by
  have ⟨_, _, _, _, pair, old, last, count⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have step' : Since H [] (inputParts r a e) d m out := step.parts inside
  have first := step'.copy (old.owned (taken_part headerTaken (b := h + 8#64) (k := 8) (by region)))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  have second := step'.copy
    (old.owned (taken_part stackTaken (b := r 2 - 152#64) (k := 8) (by region)))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  exact ⟨env, regs, w25, feed, pair.since step' (by simpa using ⟨by region, by region, by region,
    by region⟩), old.inside step' (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)),
      .inr (.inr (.inr (by region))), .inr (.inr (.inr (by region)))⟩), by rv_fact, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Parse
