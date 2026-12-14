import BtcLean.Impl.ISA.X86.EngineWitnessZeroSetup
import BtcLean.Impl.ISA.X86.ExecuteNopSpend

/-!
  # A closed AMD64 OP_0 OP_NOP rejection

  Both calls to convT use the existing deterministic responder.
  The first copied error is no longer live when Execute requests
  the second copy, so both calls can use the same output window.

  Checked claims:
  * All reached conversion requests have a valid response.
  * The constructor succeeds and Execute rejects input zero of
    the shared three-input example, in agreement with scriptCheck.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old live Segment separate prior priorSpan window)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The final conversion preserves the caller links and engine. -/
theorem rejectLive : RejectLive live (prior 5) old (window 0) :=
  ⟨fun _ _ alive _ => alive.mono dropLive.original, priorSpan (by decide),
    priorSpan (by decide)⟩

/-- The concrete responder supplies both copies for every engine
returned by the four constructor requests. -/
theorem calls :
    ∀ vm pair main alt s,
      Returned permissions live respond old 0 vm pair main alt regs .unknown memory
        entry.script 0 entry.cap s →
      ∃ during finalLive,
        ZeroCalls permissions live during finalLive respond memory old 0 vm main
          (regs 5) 0x5000 (regs 14) (invoke s 0x5000) := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨prior 5, prior 5, separate (by decide) (by decide) (by decide),
    dropLive, rejectLive, conversion _, fun t _ _ => conversion t⟩

/-- The checked constructor and Execute result agree with scriptCheck
on the empty scriptSig and OP_0 OP_NOP coin of the selected input. -/
theorem agrees :
    ZeroRun permissions live respond memory regs .unknown old 0 entry.script entry.cap 0x5000
      (Script.scriptCheck PositiveExample.flags ZeroNopExample.coins PositiveExample.index
        PositiveExample.tx) := by
  have link : readLE memory (regs 4) 8 = 0x5000 := Segment.readField (i := 17) ordered rfl
  refine Execute.returns_zeroNop PositiveExample.flags ZeroNopExample.ordered
    ZeroNopExample.selected.1 ZeroNopExample.selected.2.2 ZeroNopExample.selected.2.1
    ZeroNopExample.pk setup entry (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl (by rw [guard]; decide) objects apart stackClear unlocking locking rfl
    stackSetup stackAllocations transaction (by rw [link]; decide) ?_ ?_
    ?_ ?_ 0x5000 (by decide) calls
  · exact ⟨reload 24 rfl (text 24 rfl (by decide +kernel)),
      reload 25 rfl (text 25 rfl (by decide +kernel)),
      reload 23 rfl (text 23 rfl (by decide +kernel))⟩
  · exact ⟨reload 21 rfl (text 21 rfl (by decide +kernel)),
      reload 27 rfl (text 27 rfl (by decide +kernel)),
      reload 42 rfl (descriptor 41 rfl (by decide +kernel)),
      readable (by decide)⟩
  · exact ⟨reload 32 rfl (text 32 rfl (by decide +kernel)),
      reload 18 rfl (text 18 rfl (by decide +kernel)),
      reload 41 rfl (descriptor 40 rfl (by decide +kernel))⟩
  · exact ⟨reload 22 rfl (text 22 rfl (by decide +kernel)),
      reload 30 rfl (text 30 rfl (by decide +kernel)),
      reload 31 rfl (text 31 rfl (by decide +kernel))⟩

/-- The first of the three inputs returns ErrEvalFalse. -/
theorem rejected :
    ZeroRun permissions live respond memory regs .unknown old 0 entry.script entry.cap
      0x5000 false := by
  rw [← ZeroNopExample.rejected]
  exact agrees

end BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop
