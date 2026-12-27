import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt

/-!
  # A global variable of Go that points to a big integer

  The program sets such a variable before `main` starts. No function changes
  the variable or the integer after that.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The variable at `p` points to the integer `z` at `a`. -/
structure BigGlobal (G : Program) (S : Given) (p a d : Word) (len cap : Nat) (z : Int) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (p, 8)
  /-- No function changes it. -/
  own : Within S.I (p, 8)
  /-- It points to the integer. -/
  ptr : readLE S.start p 8 = a
  /-- The integer. -/
  big : BigAt G S a d len cap z

end BtcLean.Impl.ISA.RV64.Go
