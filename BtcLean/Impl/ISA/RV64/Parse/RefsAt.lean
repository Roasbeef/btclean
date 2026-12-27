import BtcLean.Impl.ISA.RV64.Parse.RefRegs

/-!
  # The loop of Core's reader of a block's transactions on RV64

  Checked claims:
  * `RowsLoop.flag`: the loop keeps the caller's flag for witness data.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- The facts of the loop. A transaction takes at least ten bytes. -/
abbrev RefsAt (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H cell kind v refLayout r m a b h size 5000 5120 10 n bs d cap c xs k rest heap

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d d' : Word}
  {size n k k' c c' cap cap' : Nat} {bs rest rest' : List UInt8} {xs xs' : List Tx}
  {m heap out : Memory} {r : Nat → Word}

/-- The loop keeps the caller's flag for witness data. -/
theorem RowsLoop.flag (s : RefsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (s' : RefsAt p lib H cell kind v r m a b h size n bs d' cap' c' xs' k' rest' out)
    (site : ReaderSite p r a b h size 5120 24) (owns : ReaderOwns H r a b h size 5120 24 m)
    (allow : WitnessAllowed p (r 10) heap) (same : Frozen p heap out) :
    WitnessAllowed p (r 10) out := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have first := s.since.copy owns.pair (by simpa using ⟨eight, seven, four⟩)
  have second := s'.since.copy owns.pair (by simpa using ⟨eight, seven, four⟩)
  have one : readLE heap (r 10) 8 = readLE m (r 10) 8 := by
    clear second
    rv_fact
  have two : readLE out (r 10) 8 = readLE m (r 10) 8 := by
    clear first
    rv_fact
  exact allow.frozen same (two.trans one.symm)

end BtcLean.Impl.ISA.RV64.Parse
