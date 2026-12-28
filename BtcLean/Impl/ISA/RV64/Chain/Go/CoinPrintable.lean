import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime

/-!
  # The values that btcd prints in errors about coins

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `Sprintf` can print the value at `p` with the type at `t`, also if it is an outpoint or an
amount. The memory of the value lies in the ranges `l`. -/
inductive CoinPrintable (G : Program) (m : Memory) (l : List (Word × Nat)) (p : Word) :
    Word → Prop
  /-- A value of the other types. -/
  | plain {t : Word} (h : Printable G m l p t) : CoinPrintable G m l p t
  /-- An outpoint. Its method `String` writes the hash and the index. -/
  | outPoint (shown : Shown G.p.readable 4 (p, 36)) (use : Covered [(p, 36)] l) :
    CoinPrintable G m l p 0x52c880#64
  /-- An amount. Its method `String` writes it in bitcoins. -/
  | amount (shown : Shown G.p.readable 8 (p, 8)) (use : Covered [(p, 8)] l) :
    CoinPrintable G m l p 0x519ec0#64

end BtcLean.Impl.ISA.RV64.Go
