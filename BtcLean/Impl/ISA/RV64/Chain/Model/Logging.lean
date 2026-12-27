import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Model.Images

/-!
  # A logger in the simple program

  The logger of the binary is an object of the package `btclog`. The simple
  library has a function at the address of its method `Debugf` that prints
  nothing.

  Checked claims:
  * `logger`: the memory has this logger, and it meets the contract.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- `Debugf` prints nothing. -/
def silent (s : State) : State := ⟨s.regs 1, s.regs, s.mem⟩

variable {serve : Word → State → State} {bytes : Array (BitVec 8)}

/-- The variable `log` has a logger. -/
theorem logger (at_ : serve 0x2bb4a0#64 = silent) (small : bytes.size ≤ 0x100000) :
    Logger (program serve) (given (parts bytes)) 0xa77560#64 0x5de560#64 logObject 0x2bb4a0#64 where
  shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  own := (logVar_loaded small).own
  table := Pinned.read_words (l := [0x5de560#64, logObject]) (logVar_loaded small).mapped (i := 0)
    (by decide)
  object := Pinned.read_words (l := [0x5de560#64, logObject]) (logVar_loaded small).mapped (i := 1)
    (by decide)
  shown' := ⟨by decide, by decide, fun _ _ => trivial⟩
  own' := (logMethod_loaded small).own
  method := Pinned.read_words (l := [0x2bb4a0#64]) (logMethod_loaded small).mapped (i := 0)
    (by decide)
  even := by decide
  debugf S r m l k _ _ _ _ _ _ _ _ :=
    leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl trivial)

end BtcLean.Impl.ISA.RV64.Chain.Model
