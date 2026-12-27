import BtcLean.Impl.ISA.RV64.Parse.RefLayout
import BtcLean.Impl.ISA.RV64.Parse.WitnessAllowed
import BtcLean.Impl.ISA.X86.Parse.ReaderOwns
import BtcLean.Impl.ISA.X86.Parse.ReaderSite
import BtcLean.Impl.ISA.X86.Parse.RowsLoop

/-!
  # The facts of the loop over shared pointers on x86-64

  Checked claims:
  * `RowsLoop.flag`: the loop keeps the caller's flag for witness data.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Parse (WitnessAllowed refLayout)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Chain Wide

/-- The facts of the loop. A transaction takes at least ten bytes. -/
abbrev RefsAt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (heap : Memory) : Prop :=
  RowsLoop p lib H fs kind v l refLayout r m a b h size 4952 5016 5024 10 n bs d cap c xs k rest
    heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d d' : Word}
  {size n k k' c c' cap cap' : Nat} {bs rest rest' : List UInt8} {xs xs' : List Tx}
  {m heap out : Memory} {r : Nat → Word}

/-- The loop keeps the caller's flag for witness data. -/
theorem RowsLoop.flag (s : RefsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (s' : RefsAt p lib H fs kind v l r m a b h size n bs d' cap' c' xs' k' rest' out)
    (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m)
    (allow : WitnessAllowed (user p) (r 7) heap) (same : Frozen (user p) heap out) :
    WitnessAllowed (user p) (r 7) out := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have first := s.since.copy owns.pair (by simpa using ⟨eight, seven, four⟩)
  have second := s'.since.copy owns.pair (by simpa using ⟨eight, seven, four⟩)
  have one : readLE heap (r 7) 8 = readLE m (r 7) 8 := by
    clear second
    x_fact
  have two : readLE out (r 7) 8 = readLE m (r 7) 8 := by
    clear first
    x_fact
  exact allow.frozen same (two.trans one.symm)

end BtcLean.Impl.ISA.X86.Parse
