import BtcLean.Impl.ISA.RV64.Chain.Objects.BytesAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt

/-!
  # A witness stack in the memory of Core

  Checked claims:
  * `ItemAt.frozen`: an item survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {bytes : List UInt8}

/-- An item of a witness stack is a vector of bytes. -/
structure ItemAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The header. -/
  header : Given p 8 (a, 24)
  /-- The bytes. -/
  stored : ∃ b, readLE m a 8 = b ∧ readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 bytes.length ∧
    BytesAt p b bytes m

/-- An item survives changes of writable bytes. -/
theorem ItemAt.frozen (h : ItemAt p a bytes m) (keep : Frozen p m heap) :
    ItemAt p a bytes heap := by
  obtain ⟨b, first, last, text⟩ := h.stored
  exact ⟨h.header, b, (h.header.first keep 8 (by decide)).trans first,
    (h.header.field keep 8 8 (by decide)).trans last, text.frozen keep⟩

instance steadyItem : Fact (Steady p (ItemAt p)) := ⟨ItemAt.frozen⟩

/-- A witness stack is a vector of items. -/
abbrev StackAt (p : Permissions) : Word → List (List UInt8) → Memory → Prop :=
  VectorAt p (ItemAt p) 24

instance steadyStack : Fact (Steady p (StackAt p)) := ⟨fun h keep => VectorAt.frozen h keep⟩

end BtcLean.Impl.ISA.RV64.Chain
