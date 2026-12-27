import BtcLean.Impl.ISA.RV64.Chain.VectorPush

/-!
  # The type `Enlarged`

  This type belongs to `NewBlock.lean`:
  a new block for the height in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Later)
open BtcLean.Impl.ISA.RV64.CoreSpend (Data)
open BtcLean.Impl.ISA.RV64.Wide
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function has a new block at `d` with `size` bytes for the vector at `vec`, and the next byte
`x` is in it. The memory before the request is `h0`, and the memory after the request is `h1`. The
allocator uses the stack `T`, and the function writes to the ranges `R` of its stack `S`. -/
structure Enlarged (p : Permissions) (H : Heap (Data p)) (S T : Word × Nat)
    (R : List (Word × Nat)) (vec : Word) (m : Memory) (spent : Nat) (bytes : List UInt8)
    (x : UInt8) (b d : Word) (cap size : Nat) (h0 h1 heap : Memory) : Prop where
  /-- The vector before the request. -/
  held : HeldVector p H S vec m spent bytes b cap h0
  /-- The stack is in use. -/
  taken : H.Owned m S.1 S.2
  /-- The allocator uses the stack below the function. -/
  low : Part T S
  /-- The function writes to its own stack. -/
  inner : ∀ q ∈ R, Part q S
  /-- The request. -/
  grant : H.Grant [T] h0 h1 size d
  /-- The new block has room for the byte. -/
  more : bytes.length < size
  /-- The new block is small. -/
  small : size ≤ 57344
  /-- The function may read and write the new block. -/
  own : Owned p.readable p.writable 1 (d, size)
  /-- The function has written to the new block and to its stack. -/
  stores : Changes ((d, size) :: R) h1 heap
  /-- The next byte. -/
  byte : heap (d + word bytes.length) = x.toBitVec
  /-- Fixed memory is unchanged. -/
  later : Later p h0 heap

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
