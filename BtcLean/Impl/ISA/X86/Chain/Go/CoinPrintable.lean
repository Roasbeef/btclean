import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The values that btcd's coin errors print

  Checked claims:

  * `CoinPrintable` adds outpoints and amounts to the values that `Sprintf` can print
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Held Unseen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `Sprintf` can print the value at `p` with the type at `t`, also if it is an outpoint or an
amount. The memory of the value lies in the ranges `l`. -/
inductive CoinPrintable (G : Program) (m : Memory) (l : List (Word × Nat)) (p : Word) :
    Word → Prop
  /-- A value of the other types. -/
  | plain {t : Word} (h : Printable G m l p t) : CoinPrintable G m l p t
  /-- An outpoint. Its method `String` writes the hash and the index. -/
  | outPoint (shown : Shown (reads G.p) 4 (p, 36)) (use : Covered [(p, 36)] l) :
    CoinPrintable G m l p 0xa4fee0#64
  /-- An amount. Its method `String` writes it in bitcoins. -/
  | amount (shown : Shown (reads G.p) 8 (p, 8)) (use : Covered [(p, 8)] l) :
    CoinPrintable G m l p 0xa3d5c0#64

end BtcLean.Impl.ISA.X86.Go
