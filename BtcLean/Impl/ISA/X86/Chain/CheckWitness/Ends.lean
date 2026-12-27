import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The type `Ends`

  This type belongs to `Start.lean`:
  the start of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Rows TxRefAt)
open Wide

/-- The transactions of the block in registers. -/
structure Ends (p : Permissions) (a : Word) (tx : Tx) (xs : List Tx) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The start. -/
  u0 : u 0 = a
  /-- The end. -/
  u6 : u 6 = a + BitVec.ofNat 64 (16 * (tx :: xs).length)
  /-- The records fit. -/
  room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63
  /-- The records. -/
  rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
