import BtcLean.Impl.ISA.RV64.Parse.ItemLayout
import BtcLean.Impl.ISA.RV64.Parse.ItemRegs
import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # The state inside a round of Core's witness loop on RV64

  Checked claims:
  * `ItemMid.next`: a step that changes the stream, the record of the item and
    the stack below the locals keeps the facts.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- The facts inside a round. The item is at `e`, the vector of items has its
header at `h`, and `heap` is the memory at the start of the round. -/
structure ItemMid (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size : Nat) (heap : Memory) (c : Nat) (rest : List UInt8)
    (u : Nat → Word) (m : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H cell kind v m
  /-- The registers. -/
  regs : ItemRegs r h u
  /-- The end of the item. -/
  u19 : u 19 = e + 24#64
  /-- The stream. -/
  feed : StreamAt p H a b size rest m
  /-- The argument. -/
  pair : PairAt p H (r 10) a m
  /-- What has changed. -/
  step : Since H [] [(a, 32), (h + 8#64, 8), (e, 24), (r 2 - 4992#64, 4624)] c heap m
  /-- The vector ends behind the item. -/
  last : readLE m (h + 8#64) 8 = e + 24#64

/-- What the parts of a round may change. -/
abbrev itemParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e, 24), (r 2 - 4992#64, 4624)]

/-- What one round of the loop has done. The new item is at `e`. -/
def ItemDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 1 ≤ rest.length ∧
    t.pc = coreRV64ReadTxBase + 1076#64 ∧
    ItemMid p lib H cell kind v r a b h e size heap (rest.length - rest'.length) rest'
      t.regs t.mem ∧
    Made H itemLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := CountedList UInt8) rest = none ∧ Thrown t)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e : Word}
  {size c d : Nat} {rest rest' : List UInt8} {heap m out : Memory} {r u w : Nat → Word}
  {S : List (Word × Nat)}

/-- Another way to write the cost. -/
theorem ItemMid.cast (s : ItemMid p lib H cell kind v r a b h e size heap c rest u m)
    (same : c = d) : ItemMid p lib H cell kind v r a b h e size heap d rest u m := same ▸ s

/-- One more part. -/
theorem ItemMid.next (s : ItemMid p lib H cell kind v r a b h e size heap c rest u m)
    (site : ReaderSite p r a b h size 4992 24) (spot : RowSpot H r a b h size 4992 24 e heap)
    (headerTaken : H.Owned heap h 24)
    (step : Since H [] S d m out) (inside : Covered S (itemParts r a e))
    (env : ParseHost p lib H cell kind v out) (feed : StreamAt p H a b size rest' out)
    (regs : ItemRegs r h w) (w19 : w 19 = e + 24#64) :
    ItemMid p lib H cell kind v r a b h e size heap (c + d) rest' w out := by
  have ⟨_, _, _, _, pair, old, last⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have step' : Since H [] (itemParts r a e) d m out := step.parts inside
  have first := step'.copy (old.owned (taken_part headerTaken (b := h + 8#64) (k := 8) (by region)))
    (by simpa using ⟨by region, by region, by region⟩)
  exact ⟨env, regs, w19, feed, pair.since step' (by simpa using ⟨by region, by region, by region⟩),
    old.inside step' (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)),
      .inr (.inr (.inr .refl))⟩), by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Parse
