import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.Spend.BodyAlignedKept
import BtcLean.Impl.ISA.Timelock

/-!
  # The witness of an input in btcd's memory

  The record of a transaction input has the slice of its witness. For a witness
  program the engine has the address and the length of the program, which is a part of
  the output script or of the redeem script. This module does not depend on the
  architecture.

  Checked claims:
  * These facts depend only on the inputs of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Spend (TxRead.Aligned TxRead.Spans TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` refers to the witness of the input `i` and to the bytes of
the program. The items are in the order of the stack, so the last one of the witness is
the first one here. -/
structure WitnessInput (p : Permissions) (vm : Word) (i : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room : Nat) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- The transaction. -/
  tx : TxRead.Spans (Seen p I) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (vm + 8)
  /-- The index of the input. -/
  index : Span (Seen p I) (vm + 72) 8 ∧ readLE m (vm + 72) 8 = word i ∧
    i < TxRead.count m (vm + 16)
  /-- The slice of the witness. -/
  slice : SliceAt m (TxRead.entry m (vm + 16) i + 64) wit (word items.length) (word room)
  /-- Its items. -/
  witness : Witnessed p I m wit items
  /-- They fit the main stack. -/
  few : items.length ≤ 1000
  /-- The bytes of the program. -/
  bytes : Span (Seen p I) prog program.length ∧
    ∀ i (h : i < program.length), m (prog + word i) = program[i].toBitVec
  /-- The program has an address and a Go length. -/
  some : prog ≠ 0 ∧ program.length < 2 ^ 63

variable {p : Permissions} {vm prog wit : Word} {i room : Nat} {program : List UInt8}
  {items : List Item} {I J : Word → Prop} {m heap : Memory}

/-- The engine holds a version-zero program. -/
def Programs (vm prog : Word) (size : Nat) (m : Memory) : Prop :=
  readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word size ∧ readLE m (vm + 384) 8 = 0

/-- These facts depend only on the inputs. -/
theorem WitnessInput.steady (h : WitnessInput p vm i prog program wit items room I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    WitnessInput p vm i prog program wit items room J heap := by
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
      rw [ins]; exact h.index.2.2⟩, ?_, h.witness.kept same, h.few,
    ⟨h.bytes.1.mono more, fun i lt => (kept _ (h.bytes.1.2 i lt)).trans (h.bytes.2 i lt)⟩, h.some⟩
  rw [row]
  have slice := record.field 64 24 (by decide)
  exact ⟨(read_kept kept (slice.field 0 8 (by decide))).trans h.slice.1,
    (read_kept kept (slice.field 8 8 (by decide))).trans h.slice.2.1,
    (read_kept kept (slice.field 16 8 (by decide))).trans h.slice.2.2⟩

end BtcLean.Impl.ISA.Loop
