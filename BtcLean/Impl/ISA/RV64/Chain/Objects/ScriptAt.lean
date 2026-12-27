import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.RV64.Chain.Objects.BytesAt

/-!
  # A script in the memory of Core

  A script is a prevector with inline or external bytes.

  Checked claims:
  * `ScriptAt.frozen`: the script survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (Storage)
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {bytes : List UInt8}

/-- A script object of 32 bytes with its contents. -/
structure ScriptAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 8 (a, 32)
  /-- The size fits a signed number of 32 bits. -/
  small : bytes.length < 2 ^ 31
  /-- The object leads to the contents. -/
  stored : ∃ data, Storage m a data bytes.length ∧ BytesAt p data bytes m

/-- A script survives changes of writable bytes. -/
theorem ScriptAt.frozen (h : ScriptAt p a bytes m) (keep : Frozen p m heap) :
    ScriptAt p a bytes heap := by
  obtain ⟨data, stored, text⟩ := h.stored
  refine ⟨h.object, h.small, data, ?_, text.frozen keep⟩
  have size := h.object.field keep 28 4 (by decide)
  have ptr := h.object.first keep 8 (by decide)
  unfold Storage at stored ⊢
  rw [show a + 28 = a + word 28 from rfl] at stored ⊢
  rwa [size, ptr]

end BtcLean.Impl.ISA.RV64.Chain
