import BtcLean.Impl.ISA.Core.StackItemsPrefix
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceResult

/-!
  # The RV64 interpreter stack after a sequence of pops

  A decrease in depth changes the end field. It leaves the
  capacity and the separate reader allocation unchanged.

  Checked claims:
  * A valid shorter header and unchanged protected reads give
    ownership of every remaining element and the reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems restrictFresh priorAppend)

variable {p : Permissions} {live : Word → Prop} {heap out : Memory}
  {items rest : Items} {stack array buf : Word} {count cap : Nat}

/-- Removing a suffix keeps the original array and reader capacity
whenever the new header describes the retained nonempty prefix
and the occupied storage is unchanged. -/
theorem Store.pop (h : Store p live heap stack (items ++ rest) array count buf cap)
    (pos : 0 < items.length)
    (head : Output.Header out stack array (array + word (24 * items.length))
      (array + word (24 * count)))
    (same : ∀ a k, Span (protect live (items ++ rest) array count) a k →
      (∀ b n, Span live b n → DisjointRead b n a k) → readLE out a k = readLE heap a k) :
    Store p live out stack items array count buf cap := by
  obtain ⟨occupied, owned, slots⟩ := h.afterReads same
  refine ⟨pos, ?_, head, ⟨occupied.prefix, owned.prefix,
    restrictFresh slots (fun _ hx => priorAppend rest hx)⟩, restrictFresh h.reader ?_⟩
  · exact (Nat.le_add_right _ _).trans (List.length_append ▸ h.fits)
  intro x hx
  exact Or.imp_left (priorAppend rest) hx

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
