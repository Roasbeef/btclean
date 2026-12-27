import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Outputs

/-!
  # The type `Found`

  This type belongs to `Start.lean`:
  the start of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxAt)
open Wide

/-- The search for the commitment has found the output `k` of the transaction at `d`. -/
structure Found (p : Permissions) (tx : Tx) (k : Nat) (d : Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The transaction. -/
  u9 : u 9 = d
  /-- The index. -/
  u12 : u 12 = indexWord k
  /-- The object. -/
  object : TxAt (user p) d tx heap

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
