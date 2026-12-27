import BtcLean.Impl.ISA.RV64.Parse.ItemLayout
import BtcLean.Impl.ISA.RV64.Parse.ItemStart
import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.ReaderSite
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # Inside a round of Core's witness loop on x86-64

  The loop over the items of one witness stack keeps its values in the locals of
  the transaction reader.

  Checked claims:
  * `ItemSlots.copied`: the locals keep their values with their bytes.
  * `ItemMid.next`: the facts of a round survive every step of the round.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt ItemBlank itemLayout Made)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e f f' : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)}

/-- The locals of the transaction reader that the loop over the items of the
witness stack with its header at `h` uses. The next item is at `e`. -/
structure ItemSlots (r : Nat → Word) (h e : Word) (goal n : Nat) (m : Memory) : Prop where
  /-- The argument. -/
  pair : readLE m (r 4 - 304#64) 8 = r 7
  /-- The place of the next item. -/
  item : readLE m (r 4 - 296#64) 8 = e
  /-- The input, which has the stack 80 bytes behind its start. -/
  input : readLE m (r 4 - 288#64) 8 = h - 80#64
  /-- The end of the batch. -/
  goal : readLE m (r 4 - 280#64) 8 = BitVec.ofNat 64 goal
  /-- The number of items. -/
  count : readLE m (r 4 - 264#64) 8 = BitVec.ofNat 64 n

/-- The locals keep their values with their bytes. -/
theorem ItemSlots.copied (s : ItemSlots r h e goal n m)
    (same : Copy m heap (r 4 - 304#64) (r 4 - 304#64) 48) : ItemSlots r h e goal n heap := by
  obtain ⟨one, two, three, four, five⟩ := s
  constructor <;> x_fact

/-- The facts inside a round. The item is at `e`, the vector of items has its
header at `h`, and `heap` is the memory at the start of the round. The local for
the place of the next item holds `f`. -/
structure ItemMid (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e f : Word) (size goal n : Nat) (heap : Memory) (c : Nat)
    (rest : List UInt8) (u : Nat → Word) (m : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v m
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 312#64
  /-- The end of the item. -/
  u13 : u 13 = e + 24#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The locals. -/
  slots : ItemSlots r h f goal n m
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest m
  /-- The argument. -/
  pair : PairAt (user p) H (r 7) a m
  /-- What has changed. -/
  step : Since H [] [(a, 32), (h + 8#64, 8), (e, 24), (r 4 - 4824#64, 4568)] c heap m
  /-- The vector ends behind the item. -/
  last : readLE m (h + 8#64) 8 = e + 24#64

/-- What the parts of a round may change. -/
abbrev itemParts (r : Nat → Word) (a e : Word) : List (Word × Nat) :=
  [(a, 32), (e, 24), (r 4 - 4824#64, 4568)]

/-- What one round of the loop has done. The new item is at `e` behind `len`
others, and the code has tested for the end of the batch. -/
def ItemDone (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size goal n len : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 1 ≤ rest.length ∧
    t.pc = (if goal ≤ len + 1 then coreAMD64ReadTxBase + 1968#64
      else coreAMD64ReadTxBase + 1328#64) ∧ t.fsBase = fs ∧
    ItemMid p lib H fs kind v r a b h e (e + 24#64) size goal n heap
      (rest.length - rest'.length) rest' t.regs t.mem ∧
    Made H itemLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := CountedList UInt8) rest = none ∧ Thrown t)

/-- Another way to write the cost. -/
theorem ItemMid.cast (s : ItemMid p lib H fs kind v r a b h e f size goal n heap c rest u m)
    (same : c = d) : ItemMid p lib H fs kind v r a b h e f size goal n heap d rest u m :=
  same ▸ s

/-- One more part. -/
theorem ItemMid.next (s : ItemMid p lib H fs kind v r a b h e f size goal n heap c rest u m)
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap) (headerTaken : H.Owned heap h 24)
    (step : Since H [] S d m out) (inside : Covered S (itemParts r a e))
    (env : ParseHost p lib H fs kind v out) (feed : StreamAt (user p) H a b size rest' out)
    (u4 : w 4 = r 4 - 312#64) (u13 : w 13 = e + 24#64) (df : Forward w)
    (slots : ItemSlots r h f' goal n out) :
    ItemMid p lib H fs kind v r a b h e f' size goal n heap (c + d) rest' w out := by
  have ⟨_, _, _, _, _, _, pair, old, last⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have step' : Since H [] (itemParts r a e) d m out := step.parts inside
  have first := step'.copy (old.owned (taken_part headerTaken (b := h + 8#64) (k := 8) (by region)))
    (by simpa using ⟨by region, by region, by region⟩)
  exact ⟨env, u4, u13, df, slots, feed,
    pair.since step' (by simpa using ⟨by region, by region, by region⟩),
    old.inside step' (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)),
      .inr (.inr (.inr .refl))⟩), by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
