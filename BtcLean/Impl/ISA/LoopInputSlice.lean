import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.Spend.BodyAlignedKept
import BtcLean.Impl.ISA.Timelock

/-!
  # The witness slice of an input in btcd's memory

  The record of a transaction input has the slice of its witness. These facts do not say
  what the slice holds. This module does not depend on the architecture.

  Checked claims:
  * The facts depend only on the inputs of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Spend (TxRead.Aligned TxRead.Spans TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` refers to the input `i`, whose witness has `count` items at `wit`. -/
structure InputSlice (p : Permissions) (vm : Word) (i : Nat) (wit : Word) (count room : Nat)
    (I : Word → Prop) (m : Memory) : Prop where
  /-- The transaction. -/
  tx : TxRead.Spans (Seen p I) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (vm + 8)
  /-- The index of the input. -/
  index : Span (Seen p I) (vm + 72) 8 ∧ readLE m (vm + 72) 8 = word i ∧
    i < TxRead.count m (vm + 16)
  /-- The slice of the witness. -/
  slice : SliceAt m (TxRead.entry m (vm + 16) i + 64) wit (word count) (word room)

variable {p : Permissions} {vm wit : Word} {i count room : Nat} {I J : Word → Prop}
  {m heap : Memory}

/-- These facts depend only on the inputs. -/
theorem InputSlice.steady (h : InputSlice p vm i wit count room I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : InputSlice p vm i wit count room J heap := by
  have kept : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  have more : ∀ x, Seen p I x → Seen p J x := fun x s => ⟨s.1, (same x s.2).1⟩
  have eight : vm + 8 + 8 = vm + 16 := by rw [BitVec.add_assoc]; rfl
  have lt : i < TxRead.count m (vm + 8 + 8) := by rw [eight]; exact h.index.2.2
  have many := (h.tx.header.field 8 16 (by decide))
  have ins : TxRead.count heap (vm + 16) = TxRead.count m (vm + 16) := by
    rw [← eight]
    exact congrArg BitVec.toNat (read_kept kept (many.field 8 8 (by decide)))
  have row : TxRead.entry heap (vm + 16) i = TxRead.entry m (vm + 16) i := by
    have table := h.tx.ins.field (8 * i) 8 (by omega)
    rw [← eight, TxRead.entry, TxRead.entry,
      show readLE heap (vm + 8 + 8) 8 = readLE m (vm + 8 + 8) 8 from
        read_kept kept (h.tx.header.field 8 8 (by decide))]
    exact read_kept kept table
  have record := h.tx.input i lt
  rw [eight] at record
  refine ⟨(TxRead.Spans.kept kept h.tx).mono more, h.lined.kept kept h.tx,
    ⟨h.index.1.mono more, (read_kept kept h.index.1).trans h.index.2.1, by
      rw [ins]; exact h.index.2.2⟩, ?_⟩
  rw [row]
  have slice := record.field 64 24 (by decide)
  exact ⟨(read_kept kept (slice.field 0 8 (by decide))).trans h.slice.1,
    (read_kept kept (slice.field 8 8 (by decide))).trans h.slice.2.1,
    (read_kept kept (slice.field 16 8 (by decide))).trans h.slice.2.2⟩

end BtcLean.Impl.ISA.Loop
