import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # Byte strings among the inputs of a Go function

  A script, a hash or a witness item is a range of bytes that no function
  changes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The input range at `d` holds these bytes. -/
structure Text (G : Program) (S : Given) (d : Word) (bytes : List UInt8) : Prop where
  /-- The bytes can be read. -/
  shown : Shown G.p.readable 1 (d, bytes.length)
  /-- No function changes them. -/
  own : Within S.I (d, bytes.length)
  /-- Their values. -/
  value : ∀ j (h : j < bytes.length), S.start (d + BitVec.ofNat 64 j) = bytes[j].toBitVec

end BtcLean.Impl.ISA.RV64.Go
