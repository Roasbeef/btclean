import BtcLean.Impl.ISA.RV64.Decode.ReaderLibrary

/-!
  # What btcd's block reader needs

  Checked claims: none. The module has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The libraries of the transaction reader and the channel of the small buffers. -/
structure BlockLibrary (G : Program) (S : Given) (pool : Nat → Word) : Prop
    extends ReaderLibrary G S pool where
  /-- The variable with the channel can be read. -/
  channel_shown : Shown G.p.readable 8 (bufferChannel, 8)
  /-- No function changes it. -/
  channel_own : Within S.I (bufferChannel, 8)

end BtcLean.Impl.ISA.RV64.Decode
