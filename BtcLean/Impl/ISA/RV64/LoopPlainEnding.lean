import BtcLean.Impl.ISA.RV64.LoopEnding
import BtcLean.Impl.ISA.RV64.LoopResumed

/-!
  # The end of a P2SH input without a witness program on RV64

  The engine has no witness program. The redeem script is the last script.

  Checked claims:
  * The loop returns the verdict of the Script rule on the redeem script and the
    items below it.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {S : Scripts}

/-- The redeem script decides alone. -/
theorem alone_ends (T : TurnNeeds j lib S) (P : HashNeeds j lib S) (first : j.pl.index = 0)
    (R : ∀ arr x, arr.toNat % 8 = 0 → x.bytes.length ≤ 520 →
      StepNeeds (Job.redeem (Job.at_ j S 1) arr x) lib) :
    Ending j lib S (3 * j.H.charge 24) [] (fun _ m => readLE m (j.pl.vm + 392) 8 = 0)
      (fun _ => True) (RunsAlone j.ctx) where
  steady fits _ _ m heap plain _ same := by
    have base : (j.pl.vm + 384).toNat + 48 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (384 : Word).toNat = 384 by decide]
      omega
    have := read_part same base (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans plain
  quiet _ _ plain := .inl plain
  parses _ _ := parses_accepted
  exits _ small top plain _ more :=
    more.exits (fun arr lined => R arr _ lined small) (T.at_ (by omega)) P.check top plain le_rfl

end BtcLean.Impl.ISA.RV64.Loop
