import BtcLean.Impl.ISA.RV64.Decode.TxSite

/-!
  # An output before the copy loops

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- In the memory `M`, the address of output `i` is at its place in the array at `O`. The output
is at `b`. The slices `cells` are at other places. -/
structure OutputLink (G : Program) (W : List (Word × Nat)) (M : Memory)
    (cells : List (Word × List UInt8)) (O b : Word) (i : Nat) : Prop where
  /-- The address of the output. -/
  link : readLE M (O + BitVec.ofNat 64 (8 * i)) 8 = b
  /-- The address can be read. -/
  shownQ : Shown G.p.readable 8 (O + BitVec.ofNat 64 (8 * i), 8)
  /-- The output can be read. -/
  shownB : Shown G.p.readable 8 (b, 32)
  /-- The address is a part of the transaction. -/
  inQ : Inside [(O + BitVec.ofNat 64 (8 * i), 8)] W
  /-- The loops do not change the address. -/
  farQ : ∀ c ∈ cells, Apart (O + BitVec.ofNat 64 (8 * i), 8) (c.1, 24)

end BtcLean.Impl.ISA.RV64.Decode
