import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePop
import BtcLean.Impl.ISA.RV64.EvalInitialPublished

/-!
  # Popping a prefix of allocated and null vectors

  Checked claims:
  * The shorter header preserves the prefix, every allocated byte and the reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open Sequence (protect)
open StackItems (Items restrictFresh priorAppend)
variable {p : Permissions} {live : Word → Prop} {heap out : Memory} {items rest : Items}
  {stack array buf : Word} {count cap : Nat}

/-- Removing a suffix keeps the original array and reader capacity
whenever the new header describes the retained nonempty prefix
and the occupied storage is unchanged. -/
theorem Slots.pop (h : Slots p live heap stack (items ++ rest) array count buf cap)
    (pos : 0 < items.length)
    (head : Output.Header out stack array (array + word (24 * items.length))
      (array + word (24 * count)))
    (same : ∀ a k, Span (protect live (items ++ rest) array count) a k →
      (∀ b n, Span live b n → DisjointRead b n a k) → readLE out a k = readLE heap a k) :
    Slots p live out stack items array count buf cap := by
  obtain ⟨occupied, owned, slots⟩ := h.afterReads same
  refine ⟨pos, ?_, head, ⟨occupied.prefix, owned.prefix,
    restrictFresh slots (fun _ hx => priorAppend rest hx)⟩, restrictFresh h.reader ?_⟩
  · exact (Nat.le_add_right _ _).trans (List.length_append ▸ h.fits)
  intro x hx
  exact Or.imp_left (priorAppend rest) hx

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
