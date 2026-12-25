import BtcLean.Impl.ISA.RecordCopy
import BtcLean.Impl.ISA.RV64.TapscriptClear

/-!
  # A Go routine copies a record inside its frame on RV64

  A large record moves from one place of a frame to another one word at a time.
  The compiler emits a loop for the first part and separate moves for the rest.
  This module states what one move adds, so that a proof needs no list of all
  copied words.

  Checked claims:
  * One load and one store copy the next word and keep the source.
  * The known words of the frame outside the target stay known.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot (Copied)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g a b w base : Word} {depth cost top src dst k : Nat}
  {I : Word → Prop} {start first m m0 : Memory} {l : Fields} {area : List (Nat × Nat)}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- One load and one store copy the next word. -/
theorem copyWord {pc : Word} {r : Nat → Word}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (c : Copied sp src dst m0 m k) (linked : Linked p I start (base, code))
    (avoid : Avoid l [(dst + 8 * k, 8)] top) (fits : Within [(dst + 8 * k, 8)] area)
    (bound : k < 36 ∧ src + 288 ≤ top ∧ dst + 288 ≤ top ∧ (src + 288 ≤ dst ∨ dst + 288 ≤ src))
    (get : Slot top (word (src + 8 * k)) 8) (slot : Slot top (word (dst + 8 * k)) 8)
    (from_ : b = sp + word (src + 8 * k)) (at_ : a = sp + word (dst + 8 * k))
    (value : w = readLE m b 8)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      Copied sp src dst m0 q (k + 1) → Text.Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.readable b 8 ∧ DataAccess p.writable a 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m a w⟩ post := by
  subst value from_ at_
  have frame := h.frame
  have next := h.save (w := readLE m (sp + word (src + 8 * k)) 8) (dst + 8 * k) 8 avoid fits
    (by dsimp only; omega) (Scan.read_eight _ _ _)
  refine ⟨frame.get get, frame.grant slot, run _ (next.forget fun _ => .tail _)
    (c.next bound (fun off gap inner => ?_) (Scan.read_eight _ _ _)) (linked.now next.frame)⟩
  exact (frame.clear (by omega) (by dsimp only; omega) (by dsimp only; omega)).read_store _ _

end BtcLean.Impl.ISA.RV64.Taproot
