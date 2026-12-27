import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.BufferIs

/-!
  # The reader of a message

  btcd reads a message from the network into memory first. The decoders read
  from a bytes.Buffer with these bytes.

  Checked claims:

  * `BufferAt.same`: writes to other places keep the buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The buffer at `b` returns the bytes `bs` next. -/
def BufferAt (G : Program) (S : Given) (m : Memory) (b : Word) (bs : List UInt8) : Prop :=
  ∃ d len cap off, BufferIs G S m b d len cap off bs

/-- Writes to other places keep the buffer. -/
theorem BufferAt.same {G : Program} {S : Given} {m heap : Memory} {b : Word} {bs : List UInt8}
    (h : BufferAt G S m b bs) (same : Same (b, 40) m heap) : BufferAt G S heap b bs := by
  obtain ⟨d, len, cap, off, ptr, length, space, done, sum, fit, small, text⟩ := h
  exact ⟨d, len, cap, off, (same.read (by region)).trans ptr, (same.read (by region)).trans length,
    (same.read (by region)).trans space, (same.read (by region)).trans done, sum, fit, small, text⟩

end BtcLean.Impl.ISA.RV64.Decode
