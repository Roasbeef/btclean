import SailExecuteKeyVerifyFailure

/-!
  # Both error service responses on one paired path

  Record each reached call once. The next continuation must hold
  for every admitted response, with a witness at each service.

  Checked claims:
  * Each scratch pair has a connected ordinary mismatch path.
  * Continuing that path preserves both response quantifiers.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (StringReturned ErrorReply Mismatch)

set_option maxRecDepth 65536

variable {u y : State} {stringScratch boxScratch : Memory} {P Q : State → Prop}

/-- The original checked calls, paired returns and their service
responses have the same intermediate states. -/
def FailurePath (stringScratch boxScratch : Memory) (u y : State) : Prop :=
  ∃ a b c back, PairedConcat u a ∧ StringResponse stringScratch u a b ∧
    PairedBox b c ∧ BoxResponse boxScratch b c back ∧ ReturnedError back y

/-- The paired return supplies the ordinary mismatch contract
without changing the caller or either scratch assignment. -/
theorem FailurePath.client (run : FailurePath stringScratch boxScratch u y) :
    Mismatch stringScratch boxScratch u y := by
  obtain ⟨a, b, c, back, _, ⟨z, data, spill, _⟩, _,
    ⟨w, box, slots, _⟩, exit, err, bytes⟩ := run
  exact ⟨⟨a, b, c, back, ⟨z, data, spill⟩, ⟨w, box, slots⟩, exit.1⟩, err, bytes⟩

/-- Both primitive calls admit responses. Each admitted pair
continues through the paired epilogues to the same dispatcher. -/
def ThroughFailure (stringScratch boxScratch : Memory) (u : State) (next : State → Prop) : Prop :=
  ∃ a, PairedConcat u a ∧ (∃ b, StringReturned stringScratch u a b) ∧
    ∀ b, StringReturned stringScratch u a b → StringResponse stringScratch u a b ∧
      ∃ c, PairedBox b c ∧ (∃ back, ErrorReply boxScratch b c back) ∧
        ∀ back, ErrorReply boxScratch b c back → BoxResponse boxScratch b c back ∧
          ∃ y, ReturnedError back y ∧ next y

/-- A concrete pair of replies gives one connected path to
the returned error. -/
theorem ThroughFailure.witness (run : ThroughFailure stringScratch boxScratch u P) :
    ∃ y, FailurePath stringScratch boxScratch u y ∧ P y := by
  obtain ⟨a, call, ⟨b, reply⟩, afterString⟩ := run
  obtain ⟨string, c, box, ⟨back, copy⟩, afterBox⟩ := afterString b reply
  obtain ⟨error, y, returned, next⟩ := afterBox back copy
  exact ⟨y, ⟨a, b, c, back, call, string, box, error, returned⟩, next⟩

/-- The continuation receives the particular paired path chosen
by each pair of admissible replies. -/
theorem ThroughFailure.extend (run : ThroughFailure stringScratch boxScratch u P)
    (step : ∀ y, FailurePath stringScratch boxScratch u y → P y → Q y) :
    ThroughFailure stringScratch boxScratch u Q := by
  obtain ⟨a, call, existsString, afterString⟩ := run
  refine ⟨a, call, existsString, fun b reply => ?_⟩
  obtain ⟨string, c, box, existsBox, afterBox⟩ := afterString b reply
  refine ⟨string, c, box, existsBox, fun back copy => ?_⟩
  obtain ⟨error, y, returned, next⟩ := afterBox back copy
  exact ⟨error, y, returned, step y
    ⟨a, b, c, back, call, string, box, error, returned⟩ next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.FailurePath.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughFailure.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughFailure.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
