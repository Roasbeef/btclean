import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.ReadBytes
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # Witness items that a reader has built on RV64

  Checked claims:
  * `made_item`: a header with the start and the end of a block of bytes is a
    finished item.
  * `made_blank`: a header of zeros is an empty item.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- An item of a witness stack has a header of 24 bytes. The reader of a
finished item looks at the first 16. -/
def itemLayout : RowLayout (CountedList UInt8) where
  holds p a x m := ItemAt p a x.val m
  step := 24
  live i := i < 16
  mono := Tighter.item

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a d : Word}
  {x : CountedList UInt8} {m : Memory}

/-- The bytes are in their own block. -/
theorem made_item (first : readLE m a 8 = d)
    (last : readLE m (a + 8#64) 8 = d + BitVec.ofNat 64 x.val.length) (text : Spells d x.val m)
    (shown : Shown p.readable 1 (d, x.val.length)) (fits : d.toNat + x.val.length < 2 ^ 64)
    (own : H.Owned m d x.val.length) (new : ∀ y, Hits (d, x.val.length) y → ¬far y) :
    Made H itemLayout far a x m := by
  refine ⟨trivial, Hits (d, x.val.length), fun y hit =>
    ⟨own.hit (r := (d, x.val.length)) hit, new y hit⟩, fun b out record moved keep => ?_⟩
  have first' := moved.field 0 8 (by decide) fun _ _ _ => by simp only [itemLayout]; omega
  have last' := moved.field 8 8 (by decide) fun _ _ _ => by simp only [itemLayout]; omega
  simp only [word, BitVec.add_zero] at first'
  exact ⟨shut_given record fun _ => .inr, d, first'.trans first, last'.trans last,
    shut_given shown fun _ => .inl, fits, fun i lt =>
      (keep _ (hits_offset lt)).trans (text i lt)⟩

/-- An empty item has no block. -/
theorem made_blank (none : x.val = []) (first : readLE m a 8 = 0#64)
    (last : readLE m (a + 8#64) 8 = 0#64) : Made H itemLayout far a x m := by
  refine made_item (d := 0#64) first ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [none]
  · simpa using last
  · exact .nil
  · exact shown_none
  · decide
  · exact fun _ no => absurd no (Nat.not_lt_zero _)
  · exact fun _ no => absurd no (Nat.not_lt_zero _)

end BtcLean.Impl.ISA.RV64.Parse
