import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashBack

/-!
  # The last code separator after x86-64 HASH160

  The switch into the locking program resets the code separator.
  It lies outside the SHA spills, all three scratch areas and the
  digest's stack slot. The verifier can later select the whole script.

  Checked claims:
  * The checked HASH160 return retains the zero separator.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z : State}

/-- The measured digest path preserves the zero code separator,
including across all three service calls and publication of the digest. -/
theorem ReturnedHash.reset (run : ReturnedHash m sig hash signature key s u first second third z) :
    readLE z.mem (window 0 + 168) 8 = 0 := by
  obtain ⟨_, _, _, y, start, call⟩ := run.start.path
  have writes : Scan.Framed y.mem u.mem hashFrame 448 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have kept : readLE u.mem (window 0 + 168) 8 = 0 :=
    (writes _ _ (separate (by decide) (by decide) (by decide))).trans start.reset
  have fixed : FixedRead (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  have range : RV64.Span (prior 4) (window 0 + 168) 8 :=
    fixed.held (priorSpan (by decide)) (priorSpan (by decide))
  exact (run.held _ _ range (separate (by decide) (by decide) (by decide))
    fixed.dup.2.2.2.2.2.1 (separate (by decide) (by decide) (by decide))).trans kept

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
