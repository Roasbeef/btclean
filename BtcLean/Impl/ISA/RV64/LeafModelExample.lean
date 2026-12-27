import BtcLean.Impl.ISA.RV64.LeafModelRun
import BtcLean.Impl.ISA.RV64.LeafModelSample

/-!
  # A complete example for the tapscript opcodes on RV64

  Checked claims:
  * One concrete spend with OP_CHECKSIG and an annex meets every premise of the proofs
    of the tapscript opcodes and of the script loop.
  * btcd's loop runs its leaf script to the end and leaves `1` on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Script.Interpreter (run run_eq_of_reflTransGen_runStep)

/-- The sample fits in the memory of the example. -/
theorem sample_fits : sample.Fits where
  scene := ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, by decide, by decide,
    by unfold Spend.WitnessFits; decide⟩
  items := rfl
  count := by decide
  args := by decide
  script := by decide
  annex := by decide
  budget := by decide

/-- The sample is a spend of the output with the Taproot program. -/
theorem sample_spends : sample.Spends sampleSpend where
  body := rfl
  index := rfl
  outs := rfl
  many := rfl
  paid := ⟨sampleCoin, rfl, rfl⟩

/-- The leaf script of the sample has no cut push. -/
theorem sample_parses : Spend.Parses sample.script := by
  unfold Spend.Parses
  decide +kernel

/-- The Script rule runs the leaf script to its end and leaves `1` on the stack. -/
theorem sample_run :
    (run (sample.job sampleSpend fee 0x2000).ctx sample.script
      (.initial sample.args.reverse sample.budget)).toOption.map (·.stack) = some [[1]] := by
  decide +kernel

/-- The premises of the opcodes, of the signature opcodes and of the loop, all of them for
the same spend, library, memory and state of the machine. -/
theorem sample_premises :
    OpcodeNeeds (sample.core sampleSpend) (library arena) sampleSpend 0x1000 32 inner ∧
      TapscriptNeeds ((sample.core sampleSpend).plain inner) (library arena) sampleSpend
        sample.annex sample.leaf 0x1400 0x1000 service 20000 ∧
      StepNeeds (sample.job sampleSpend fee 0x2000) (library arena) ∧
      Round (sample.job sampleSpend fee 0x2000) (sample.dawn 0x3000 24) sample.link sample.state :=
  ⟨leaf_opcodes sample_fits sample_spends, leaf_signatures sample_fits sample_spends,
    leaf_steps sample_fits sample_spends, leaf_round sample_fits sample_parses (by decide)⟩

/-- btcd's loop runs the leaf script to its end and leaves `1` on the stack. -/
theorem sample_runs :
    let j := sample.job sampleSpend fee 0x2000
    let w := sample.dawn 0x3000 24
    Served permissions (library arena) (fun t => ∃ w', w'.st.stack = [[1]] ∧
      Reached j w w' sample.link sample.state t) sample.state := by
  intro j w
  have ran : (run j.ctx sample.script w.st).toOption.map (·.stack) = some [[1]] := sample_run
  refine (leaf_runs sample_fits sample_spends sample_parses (by decide)).mono fun t done => ?_
  rcases done with ⟨e, wrong, -⟩ | ⟨w', steps, there⟩
  · rw [wrong] at ran
    exact absurd ran (by simp [Except.toOption])
  refine ⟨w', ?_, there⟩
  rw [run_eq_of_reflTransGen_runStep steps, run] at ran
  split at ran
  · simpa [Except.toOption] using ran
  · exact absurd ran (by simp [Except.toOption])

end BtcLean.Impl.ISA.RV64.Model
