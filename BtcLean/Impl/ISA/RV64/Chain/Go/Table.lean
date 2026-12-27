import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # Constants that the code of a Go program reads

  Compiled code reads the methods of an interface value from a table in the
  binary. It also reads large numbers from there.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

/-- The bytes of a constant are in memory, and the code can read them. -/
structure Table (G : Program) (S : Given) (a : Word) (bytes : Array (BitVec 8)) : Prop where
  /-- The bytes are in memory. -/
  constant : Constant S a bytes
  /-- They can be read. -/
  shown : Shown G.p.readable 8 (a, bytes.size)

end BtcLean.Impl.ISA.RV64.Go
