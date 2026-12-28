import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.Model.Images
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # A logger in the simple program on x86-64

  The logger of the binary is an object of the package `btclog`. The simple
  library has functions at the addresses of its methods `Debugf` and `Infof` that
  print nothing.

  Checked claims:
  * `logger` and `infoLogger`: the memory has this logger, and it meets the
    contracts.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows given logObject)
open BtcLean.Impl.ISA.RV64.Go (Constant)
open Go Wide

variable {serve : Word → State → State} {bytes : Array (BitVec 8)} {k f : Word}

private theorem logMethod_at (at_ : serve f = silent) (small : bytes.size ≤ 0x100000)
    (low : f.toNat < 2 ^ 47) (loaded : Constant (given (parts bytes)) (logTable + k)
      (Pinned.words [f])) (aligned : (logTable + k).toNat % 8 = 0)
    (fits : (logTable + k).toNat + 8 ≤ 2 ^ 47) :
    LogMethod (program serve) (given (parts bytes)) 0xfc67d0#64 k logTable logObject f where
  shown := (low_small (by decide)).shown ⟨by decide, by decide, fun _ _ => trivial⟩
  own := (logVar_loaded small).own
  table := Pinned.read_words (l := [logTable, logObject]) (logVar_loaded small).mapped (i := 0)
    (by decide)
  object := Pinned.read_words (l := [logTable, logObject]) (logVar_loaded small).mapped (i := 1)
    (by decide)
  shown' := (low_small fits).shown ⟨aligned, fits.trans (by decide), fun _ _ => trivial⟩
  own' := by
    have := loaded.own
    rwa [Pinned.words_size] at this
  method := by
    have := Pinned.read_words (l := [f]) loaded.mapped (i := 0) (Nat.lt_succ_self 0)
    rwa [BitVec.add_zero] at this
  canonical := low
  call S r g m fs l n ready _ _ _ _ _ _ _ :=
    leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial

/-- The variable `log` has a logger. -/
theorem logger (at_ : serve 0x780480#64 = silent) (small : bytes.size ≤ 0x100000) :
    Logger (program serve) (given (parts bytes)) 0xfc67d0#64 logTable logObject 0x780480#64 :=
  logMethod_at at_ small (by decide) (logMethod_loaded small) (by decide) (by decide)

/-- It has the method `Infof`, too. -/
theorem infoLogger (at_ : serve 0x7805c0#64 = silent) (small : bytes.size ≤ 0x100000) :
    InfoLogger (program serve) (given (parts bytes)) 0xfc67d0#64 logTable logObject
      0x7805c0#64 :=
  logMethod_at at_ small (by decide) (infoMethod_loaded small) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Chain.Model
