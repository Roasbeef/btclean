import BtcLean.Impl.ISA.RV64.Parse.OpenVector
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # The end of a reader of a vector on x86-64

  Checked claims:
  * `RowsLoop.done`: when no record is left, the vector represents the list that
    the decoder of the specification gives.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (OpenVector RowLayout counted_done readSize)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size low deep full full w c : Nat} {bs rest tail : List UInt8} {m heap : Memory} {r : Nat → Word}
  {α : Type} [Codec α] {L : RowLayout α} {xs : List α} {x : UInt64}

/-- The finished vector. -/
theorem RowsLoop.done (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w x.toNat
    tail d
      xs.length c xs 0 rest heap) (found : readSize bs = some (x, tail)) :
    ∃ y : CountedList α, Codec.decode bs = some (y, rest) ∧ OpenVector H L m h d y.val heap := by
  obtain ⟨y, rfl, decoded⟩ := counted_done found s.progress.finish
  exact ⟨y, decoded, s.first, s.last, s.stop, s.block, s.rows⟩

end BtcLean.Impl.ISA.X86.Parse
