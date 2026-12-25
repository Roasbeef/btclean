import BtcLean.Impl.ISA.X86.PayToHashGet
import BtcLean.Impl.ISA.X86.WitnessStartSite

/-!
  # The new stack in verifyWitnessProgram on x86-64

  Checked claim: after SetStack the function reads the main stack back with
  GetStack, because the program has version zero.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

/-- The stack is set, and the function asks for its items. -/
def Reads (c : Site) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm main wit cap : Word} {depth count cost : Nat}
    {I : Word → Prop} {start first : Memory} {s : State} {v : Setup},
    Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem →
    Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main) →
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p → 8 ≤ depth →
    Runs (here + word c.filled) sp g s → v.data ≠ 0 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64GetStackBase (here + word 2106) sp g s.mem u ∧ u.regs 0 = vm + 288

/-- Run the tests of the version. -/
macro (name := startRead) "start_read" : tactic => `(tactic| (
  intro p H sp g link vm main wit cap depth count cost I start first s v h e code user deep run
    some'
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_step text run [known% h 392 8 vm, field% e 392 8 (v.data), field% e 384 8 0]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 0]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 0]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩))

/-- The place for a key hash. -/
theorem short_reads : Reads short := by start_read

/-- The place for a script hash. -/
theorem long_reads : Reads long := by start_read

end BtcLean.Impl.ISA.X86.WitnessStart
