import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackNumber

/-!
  # The mode of numbers in btcd's script loop on x86-64

  Checked claim: the engine does not ask for minimal numbers, so PopInt can be
  called on the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The mode is the byte after the capacity of the main stack. -/
theorem mode_at (vm : Word) : vm + 288 + 24 = vm + 312 ∧ vm + 304 + word 8 = vm + 312 := by
  rw [word]
  constructor <;> bv_decide

/-- The main stack reads numbers without the rule of minimal encoding. -/
theorem lax_numbers {j : Job} {v : Visit} {m : Memory} (g : Given j v m) :
    Lax j.p v.I m (j.pl.vm + 288) := by
  unfold Lax
  rw [(mode_at _).1]
  refine ⟨g.holds.engine.read.field 312 1 (by decide), ?_, g.stage.header.2.2⟩
  have fixed := g.stage.fixed.2.field 8 1 (by decide)
  rwa [show (ground j v m).vm + 304 + BitVec.ofNat 64 8 = j.pl.vm + 312 from (mode_at _).2] at fixed

end BtcLean.Impl.ISA.X86.Loop
