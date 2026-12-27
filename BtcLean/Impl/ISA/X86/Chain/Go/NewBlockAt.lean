import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.RawAt
import BtcLean.Impl.ISA.X86.Chain.Go.BlockAt

/-!
  # A block of btcutil that has no list yet on x86-64

  The structure btcutil.Block gets the slice of its btcutil.Tx structures at the
  first call of the method Transactions. Before this call the slice is empty.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Off RawAt)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize (Codec)
open Wide

/-- The structure at `a` has this block. It has no list of transactions in the
memory `m`. -/
structure NewBlockAt (G : Program) (S : Given) (m : Memory) (a : Word) (b : BtcLean.Block) :
    Prop where
  /-- The structure can be read. -/
  shown : Shown (reads G.p) 8 (a, 104)
  /-- The place of the slice and of the flag can be written. -/
  cells : Owned (reads G.p) (writes G.p) 8 (a + 72#64, 32)
  /-- It is not on the stack. -/
  off : Off G.base (a + 72#64, 32)
  /-- No function changes the pointer to the block and the slice of the stored bytes. -/
  own : Within S.I (a, 32)
  /-- The block. -/
  msg : BlockAt G S (S.data a) b
  /-- The stored bytes are nil, or they are the serialization. -/
  raw : readLE S.start (a + 16#64) 8 = 0#64 ∨
    ∃ cap, RawAt G.base S (a + 8#64) (Codec.encode b) cap
  /-- The slice is empty. -/
  empty : readLE m (a + 80#64) 8 = 0#64
  /-- The flag is not set. -/
  flag : readLE m (a + 96#64) 1 = 0#64

end BtcLean.Impl.ISA.X86.Go
