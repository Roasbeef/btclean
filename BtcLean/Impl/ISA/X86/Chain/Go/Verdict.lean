import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # A verdict of btcd's checks on x86-64

  The checks for blocks return an error. RAX has the first word of the result:
  nil for a valid block and otherwise the method table of RuleError. The
  addresses differ between the two binaries, so this file has a definition of
  its own.
-/

namespace BtcLean.Impl.ISA.X86.Go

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

end BtcLean.Impl.ISA.X86.Go
