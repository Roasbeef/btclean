import BtcLean.Impl.ISA.LoopWitnessItems

/-!
  # Where the engine finds the witness of its input

  The engine holds the array of pointers to the inputs of the transaction and the
  number of the signed input. The record of an input holds the slice of its witness.
  This module does not depend on the architecture.

  Checked claims:
  * `SentAt.steady`: these facts depend only on the inputs of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` works on the input number `i` of `n` inputs. Its record is at
`entry`. The witness of this input has the given items, with the last one first in the
list. -/
structure SentAt (p : Permissions) (I : Word → Prop) (m : Memory)
    (vm table entry wit cap : Word) (n i : Nat) (items : List Item) : Prop where
  /-- The fixed fields of the engine are inputs of the loop. -/
  own : Span (Seen p I) vm 128
  /-- The array of pointers. -/
  inputs : readLE m (vm + word 16) 8 = table
  /-- The number of inputs. -/
  size : readLE m (vm + word 24) 8 = word n
  /-- The number of the signed input. -/
  input : readLE m (vm + word 72) 8 = word i
  /-- It names an input. -/
  inside : i < n ∧ n < 2 ^ 60
  /-- Its pointer. -/
  slot : Span (Seen p I) (table + word (8 * i)) 8 ∧
    readLE m (table + word (8 * i)) 8 = entry
  /-- The slice of its witness. -/
  record : Span (Seen p I) (entry + 64) 24 ∧
    SliceAt m (entry + 64) wit (word items.length) cap
  /-- The items. -/
  items : Witnessed p I m wit items

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {vm table entry wit cap : Word}
  {n i : Nat} {items : List Item}

/-- The facts depend only on the inputs of the loop, and more inputs do no harm. -/
theorem SentAt.steady (h : SentAt p I m vm table entry wit cap n i items)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    SentAt p J heap vm table entry wit cap n i items := by
  have byte : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  have wide {a : Word} {k : Nat} (s : Span (Seen p I) a k) : Span (Seen p J) a k :=
    s.mono fun x s => ⟨s.1, (same x s.2).1⟩
  have field (off : Nat) (fits : off + 8 ≤ 128) :
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8 :=
    read_kept byte (h.own.field off 8 fits)
  have part (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap (entry + 64 + word off) 8 = readLE m (entry + 64 + word off) 8 :=
    read_kept byte (h.record.1.field off 8 fits)
  exact {
    own := wide h.own
    inputs := (field 16 (by decide)).trans h.inputs
    size := (field 24 (by decide)).trans h.size
    input := (field 72 (by decide)).trans h.input
    inside := h.inside
    slot := ⟨wide h.slot.1, (read_kept byte h.slot.1).trans h.slot.2⟩
    record := ⟨wide h.record.1, (part 0 (by decide)).trans h.record.2.1,
      (part 8 (by decide)).trans h.record.2.2.1, (part 16 (by decide)).trans h.record.2.2.2⟩
    items := h.items.kept same }

end BtcLean.Impl.ISA.Loop
