import BtcLean.Impl.ISA.RV64.Chain.Go.Globals

/-!
  # The results of the block checks of btcd

  A check returns the Go value `error`, which has two words. The first is zero
  for the value nil. Otherwise it is the method table of the type of the error.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The first word of an error value says nil exactly when the check accepts.
Otherwise the error is a RuleError. -/
def Verdict (accept : Prop) (error : Word) : Prop :=
  (accept → error = 0#64) ∧ (¬accept → error = ruleErrorTable)

/-- The check accepts. -/
theorem Verdict.yes {accept : Prop} {error : Word} (h : accept) (nil : error = 0#64) :
    Verdict accept error := ⟨fun _ => nil, fun no => absurd h no⟩

/-- The check fails. -/
theorem Verdict.no {accept : Prop} {error : Word} (h : ¬accept) (table : error = ruleErrorTable) :
    Verdict accept error := ⟨fun yes => absurd yes h, fun _ => table⟩

end BtcLean.Impl.ISA.RV64.Go
