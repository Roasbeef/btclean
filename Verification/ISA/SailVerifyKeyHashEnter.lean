import SailVerifyKeyHashDup

/-!
  # Paired RV64 VerifyScript through OP_HASH160 entry

  The unlocking interpreter returns before the second pair of
  verifier fills. The locking interpreter starts with the same
  two items and duplicates its own top item.

  Checked claims:
  * The paired path from the public caller uses the same two
    interpreter calls and the same three live stack entries.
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

/-- The original executable coverage and Sail certificates hold
when a caller supplies the bytes outside the installed regions. -/
theorem installed {sig pk : List UInt8} (small : pk.length ≤ 10000) :
    Loaded permissions Images (memory sig pk) := by
  intro a code part
  obtain ⟨ex, _, cert⟩ := CoreSplit.initial (sig := sig) small a code part
  have frame := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  refine ⟨ex, frame.mapped (Core.SplitScript.apart ?_) ?_, cert⟩
  · cases part <;> decide +kernel
  apply EngineWitness.Segment.mappedWith
    (i := VerifySequenceFixture.imageIndex a) (VerifySequenceFixture.ordered small)
  cases part <;> rfl

/-- From the original verifier state, the first EvalScript returns
with the two selected items. The second reaches the hash handler. -/
def Prefix (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t : State) : Prop :=
  let start : State := ⟨coreRV64VerifyScriptBase, regs,
    memory sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))⟩
  AtHashAt sig hash signature key ptr address array fresh t ∧
    Loaded permissions Images t.mem ∧
    ∃ s back u old capacity,
      PairedPath start s ∧
      Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 224 (regs 10) 216 s ∧
      Verify.SequencePushed permissions live respond 0 0x5300 sp old capacity
        [(ptr, signature), (address, key)] (Script.Token.readAll sig) s back ∧
      PairedRun s (· = back) ∧ PairedPath back u ∧
      Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 u ∧
      PairedPath u t

/-- Every reached hash entry with a 20-byte commitment admits
the paired public prefix on the original installed images. -/
theorem enter {sig hash signature key : List UInt8} {ptr address array fresh : Word} {t : State}
    (size : hash.length = 20)
    (hashing : AtHashAt sig hash signature key ptr address array fresh t) :
    Prefix sig hash signature key ptr address array fresh t := by
  refine ⟨hashing, ?_⟩
  obtain ⟨old, _, _, start, step, endPath, pc, _⟩ := hashing
  obtain ⟨s, back, u, capacity, fills, call, pushed, _, more, locking,
    _, _, _, _, _, _, path, _⟩ := start
  obtain ⟨_, _, ⟨_, _, _, loop, _, free⟩, tail, ret, last⟩ := pushed.1
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  obtain ⟨first, unlocking, images⟩ :=
    CoreSequence.interpreter (installed (sig := sig) small) fills loop free tail ret last
  obtain ⟨ready, init⟩ := paired images (CoreSequence.fills more)
  have run := ((checked path).trans (duplicate step)).trans (checked endPath)
  have even : t.pc.toNat % 2 = 0 := by rw [pc]; decide
  obtain ⟨kept, finish⟩ := paired ready run
  exact ⟨kept, s, back, u, old, capacity, first, call, pushed, unlocking,
    init (CoreSequence.aligned run even), locking, finish even⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.installed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.enter

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
