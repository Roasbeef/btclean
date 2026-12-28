import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime

/-!
  # A logger in the simple program

  The logger of the binary is an object of the package `btclog`. The simple
  library has functions at the addresses of its methods `Debugf` and `Infof` that
  print nothing.

  Checked claims:
  * `logger`, `infoLogger` and `traceLogger`: the memory has this logger, and it meets the
    contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

variable {serve : Word → State → State} {bytes : Array (BitVec 8)} {k f : Word}

private theorem logMethod_at (at_ : serve f = silent) (small : bytes.size ≤ 0x100000)
    (even : f.toNat % 2 = 0) (loaded : Constant (given (parts bytes)) (0x5f0840#64 + k)
      (Pinned.words [f])) (aligned : (0x5f0840#64 + k).toNat % 8 = 0)
    (fits : (0x5f0840#64 + k).toNat + 8 ≤ 2 ^ 64) :
    LogMethod (program serve) (given (parts bytes)) 0xa87720#64 k 0x5f0840#64 logObject f where
  shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  own := (logVar_loaded small).own
  table := Pinned.read_words (l := [0x5f0840#64, logObject]) (logVar_loaded small).mapped (i := 0)
    (by decide)
  object := Pinned.read_words (l := [0x5f0840#64, logObject]) (logVar_loaded small).mapped (i := 1)
    (by decide)
  shown' := ⟨aligned, fits, fun _ _ => trivial⟩
  own' := by
    have := loaded.own
    rwa [Pinned.words_size] at this
  method := by
    have := Pinned.read_words (l := [f]) loaded.mapped (i := 0) (Nat.lt_succ_self 0)
    rwa [BitVec.add_zero] at this
  even := even
  call S r m l k _ _ _ _ _ _ _ _ :=
    leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl trivial)

/-- The variable `log` has a logger. -/
theorem logger (at_ : serve 0x2bd950#64 = silent) (small : bytes.size ≤ 0x100000) :
    Logger (program serve) (given (parts bytes)) 0xa87720#64 0x5f0840#64 logObject 0x2bd950#64 :=
  logMethod_at at_ small (by decide) (logMethod_loaded small) (by decide) (by decide)

/-- It has the method `Infof`, too. -/
theorem infoLogger (at_ : serve 0x2bda40#64 = silent) (small : bytes.size ≤ 0x100000) :
    InfoLogger (program serve) (given (parts bytes)) 0xa87720#64 0x5f0840#64 logObject
      0x2bda40#64 :=
  logMethod_at at_ small (by decide) (infoMethod_loaded small) (by decide) (by decide)

/-- And it has the method `Tracef`. -/
theorem traceLogger (at_ : serve 0x2bd950#64 = silent) (small : bytes.size ≤ 0x100000) :
    LogMethod (program serve) (given (parts bytes)) 0xa87720#64 112#64 0x5f0840#64 logObject
      0x2bd950#64 :=
  logMethod_at at_ small (by decide) (traceMethod_loaded small) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Chain.Model
