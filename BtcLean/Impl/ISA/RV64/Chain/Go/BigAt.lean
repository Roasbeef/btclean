import BtcLean.Impl.ISA.RV64.Chain.Go.Big

/-!
  # A big integer among the inputs of a Go function

  The limit of the proof of work and other parameters of the network are
  integers that no function changes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

/-- The integer at `a` has the value `z`. Its slice starts at `d` and has
`len` of `cap` words. -/
structure BigAt (G : Program) (S : Given) (a d : Word) (len cap : Nat) (z : Int) : Prop where
  /-- The integer can be read. -/
  shown : Shown G.p.readable 8 (a, 32)
  /-- So can its words. -/
  words : Shown G.p.readable 8 (d, 8 * cap)
  /-- No function changes it. -/
  own : Within S.I (a, 32)
  /-- No function changes its words. -/
  inner : Within S.I (d, 8 * cap)
  /-- Its value. -/
  value : Big S.start a d len cap z
  /-- It has at most 64 words. -/
  few : cap ≤ 64

end BtcLean.Impl.ISA.RV64.Go
