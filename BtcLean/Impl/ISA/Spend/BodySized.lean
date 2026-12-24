import BtcLean.Impl.ISA.Spend.BodyFull

/-!
  # The sizes in a Go transaction

  The serializer of btcd computes with script capacities and with the length of
  its message. Every transaction in a Go program that comes from a block or
  from the network has these sizes.

  Checked claims:
  * The sizes depend only on the bytes of the transaction.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Serialize

/-- Every script has a sufficient capacity, and the serialization is shorter
than 1 GiB. -/
structure Sized (m : Memory) (base : Word) : Prop where
  /-- The capacities. -/
  full : Full m base
  /-- The length of the serialization without witnesses. -/
  short : (Codec.encode (body m base)).length < 2 ^ 30

variable {P : Word → Prop} {m heap : Memory} {base : Word}

/-- The sizes survive every step that keeps the bytes of the transaction. -/
theorem Sized.kept (h : Sized m base) (same : ∀ x, P x → heap x = m x) (span : Spans P m base) :
    Sized heap base := ⟨h.full.kept same span, by rw [span.body same]; exact h.short⟩

end BtcLean.Impl.ISA.Spend.TxRead
