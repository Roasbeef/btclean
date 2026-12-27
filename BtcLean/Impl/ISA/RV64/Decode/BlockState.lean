import BtcLean.Impl.ISA.RV64.Decode.BlockFrame
import BtcLean.Impl.ISA.RV64.Decode.BufferAt

/-!
  # The state of btcd's block reader before the script buffer

  Checked claims: none. The module has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function has the small buffer at `p` and may take `k` from the heap. The bytes `bs` are
left. The function started in the memory `m₀`. -/
structure BlockState (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (cost : Nat)
    (p : Word) (k : Nat) (heap : Memory) (bs : List UInt8) : Prop where
  /-- The function runs. -/
  now : Now G S ⟨r 2, blockRanges r, cost, m₀⟩ (r 2 + 18446744073709551320#64) (blockDepth G)
    ((p, 8) :: blockFrame r :: blockRanges r) ((p, 8) :: blockFrame r :: blockRanges r) [(p, 8)]
    k heap
  /-- The variables. -/
  frame : BlockFrame G S r p heap
  /-- The function may write the small buffer. -/
  buf : Owned G.p.readable G.p.writable 1 (p, 8)
  /-- The small buffer meets no other range. -/
  apart : Away (p, 8) (blockFrame r :: blockRanges r)
  /-- The reader. -/
  buffer : BufferAt G S heap (r 12) bs

end BtcLean.Impl.ISA.RV64.Decode
