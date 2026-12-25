import BtcLean.Impl.ISA.RV64.CoreKeySession

/-!
  # The secp256k1 code and context of a caller

  Checked claims:
  * Storage requests and stores to the stack preserve the code, the
    pointer to the context and the context.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages

/-- The caller holds the secp256k1 context outside the stack `S`. -/
structure SecpHeld (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The code and the context are mapped. -/
  mapped : SecpMapped p base
  /-- The table entry is in use. -/
  entryOwn : H.Owned base contextEntry 8
  /-- It is not on the stack. -/
  entryAway : Apart S (contextEntry, 8)
  /-- The pointer to the context is in use. -/
  slotOwn : H.Owned base coreRV64SecpContextSlotBase 8
  /-- It is not on the stack. -/
  slotAway : Apart S (coreRV64SecpContextSlotBase, 8)
  /-- The context is in use. -/
  own : H.Owned base coreRV64SecpContextBase coreRV64SecpContextLoaded.size
  /-- It is not on the stack. -/
  away : Apart S (coreRV64SecpContextBase, coreRV64SecpContextLoaded.size)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base m : Memory}
  {cell : Word} {mine : List (Word × Nat)} {k : Nat}

/-- The facts of the verifier hold at each point of the session. -/
theorem SecpHeld.session (h : SecpHeld p H S base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : KeySession p S cell (readLE base cell 8) m :=
  ⟨ses.code work, h.mapped.work ses.write h.entryOwn h.entryAway h.slotOwn h.slotAway h.own h.away
    work, ses.read, ses.write, ⟨ses.slotRead, ses.slot work, ses.slotAway.reads, ses.tls,
    ses.canary work, ses.away.reads⟩, h.entryAway, h.slotAway, h.away⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
