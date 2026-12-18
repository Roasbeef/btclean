import SailVerifyKeyHashGrowth

/-!
  # Pairing the RV64 signature builder with Sail

  Checked claims:
  * The caller recovers the original encoded push at its
    actual return site on both storage paths.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable [Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {s t v z : State} {P Q : Word → Word → Word → State → Prop}

variable {b out : State} {data : Word}

/-- The measured marker and header lead through either an
inline write or an actual growth request and header copy. -/
theorem builder (run : BuiltPush hash signature key ptr address array data s t b out) :
    SigPath t out := by
  obtain ⟨z, y, u, v, call, mark, head, capacity, rest⟩ := run.path
  have enter := SigPath.checked (run.built.trace.trans call.trace)
  have after := ((enter.trans (inserted mark.inserted)).trans (header head.path)).trans
    (SigPath.checked capacity.trace)
  rcases rest with ⟨_, _, _, ready, finished⟩ | ⟨_, _, _, w, back, growth, ready, finished⟩
  · exact after.trans (payload ready finished)
  obtain ⟨_, _, prep, _, _, changed⟩ := growth
  exact ((after.trans (SigPath.checked prep)).trans (grow changed)).trans
    (payload ready finished)

/-- The paired builder returns to the original signature helper
with the canonical push, including the final method byte. -/
theorem pushed (images : Loaded permissions Images t.mem)
    (run : BuiltPush hash signature key ptr address array data s t b out) :
    PairedSig t out ∧ Loaded permissions Images out.mem ∧
      Core.ScriptRange out.mem data (data + Tokenizer.word (Script.pushEncoding signature).length)
        (Script.pushEncoding signature) := by
  obtain ⟨kept, path⟩ := SigPath.paired images (builder run)
  exact ⟨path (by rw [run.pushed.pc]; decide), kept, run.pushed.script⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.builder
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.pushed

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
