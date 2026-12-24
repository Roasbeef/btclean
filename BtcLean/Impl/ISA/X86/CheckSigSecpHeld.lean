import BtcLean.Impl.ISA.X86.CheckSigKeySession

/-!
  # The secp256k1 code and context of a caller

  Checked claims:
  * Storage requests and stores to the stack preserve the code, the
    pointer to the context and the context.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The caller holds the secp256k1 context outside the stack `S`. -/
structure SecpHeld (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The code and the context are mapped. -/
  mapped : SecpMapped p base
  /-- The pointer to the context is in use. -/
  slotOwn : H.Owned base coreAMD64SecpContextSlotBase 8
  /-- It is not on the stack. -/
  slotAway : Apart S (coreAMD64SecpContextSlotBase, 8)
  /-- The context is in use. -/
  own : H.Owned base coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size
  /-- It is not on the stack. -/
  away : Apart S (coreAMD64SecpContextBase, coreAMD64SecpContextLoaded.size)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base m : Memory}
  {fs : Word} {mine : List (Word × Nat)} {k : Nat}

/-- The facts of the verifier hold at each point of the session. -/
theorem SecpHeld.session (h : SecpHeld p H S base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : KeySession p S fs m :=
  ⟨ses.code work, h.mapped.work ses.write h.slotOwn h.slotAway h.own h.away work, ses.read,
    ses.write, ses.tls, ses.away, h.slotAway, h.away⟩

end BtcLean.Impl.ISA.X86.CheckSig
