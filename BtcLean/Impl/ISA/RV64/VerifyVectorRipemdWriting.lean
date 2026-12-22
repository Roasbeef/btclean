import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdWriting
import BtcLean.Impl.ISA.RV64.VerifyVectorRipemdBody

/-!
  # RIPEMD-160 input for a stack that may contain null entries

  Checked claims:
  * The interpreter supplies exactly the thirty-two output bytes of SHA-256.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable)
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u : State} {one two : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The reached Write receives the saved SHA digest, a fresh RIPEMD
receiver and the exact 32-byte length. The destination remains in s9. -/
def VectorRipemdWriting (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (one two : Memory) (x z v w u : State)
    (start : State → Prop) : Prop :=
  VectorRipemdEntry sig hash signature key ptr address array fresh one two x z v start ∧
  RipemdInitialized v w ∧ CheckedTrace permissions w u ∧ u.mem = w.mem ∧
  (∀ j, j ∉ [1, 10, 11, 12] → u.regs j = w.regs j) ∧
  u.pc = coreRV64Ripemd160WriteBase ∧ u.regs 1 = coreRV64EvalScriptBase + 13064 ∧
  u.regs 2 = child sp ∧ u.regs 10 = ripemdReceiver ∧ u.regs 11 = intermediate ∧
  u.regs 12 = 32 ∧ u.regs 25 = reader 20 ∧
  Core.Ripemd.Initial u.mem ripemdReceiver ∧ Span permissions.readable intermediate 32 ∧
  (∀ i (hi : i < (Sha256.sha256 key).length),
    u.mem (intermediate + word i) = (Sha256.sha256 key)[i].toBitVec) ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript u.mem ∧ HashText u.mem

/-- The checked constructor and caller reach Write with the exact
SHA-256 temporary as the argument and a zero initial count. -/
theorem VectorRipemdEntry.write
    (entry : VectorRipemdEntry sig hash signature key ptr address array fresh
    one two x z v start) :
    ∃ w u, VectorRipemdWriting sig hash signature key ptr address array fresh
      one two x z v w u start := by
  obtain ⟨w, initialized⟩ := entry.initialize
  have original := entry
  obtain ⟨prior, _, _, _, _, _, _, _, _, temp, dst, digest, _⟩ := entry
  have ex := prior.writing.exec
  have init := initialized
  obtain ⟨_, pc, top, saved, src, abi, effect, ctx, image, helpers⟩ := initialized
  obtain ⟨u, run, target, link, recv, data, len, same, mem⟩ :=
    ripemdWriteLink image ex saved (src.trans temp)
  rw [← pc] at run
  refine ⟨w, u, original, init, run, mem, same, target, link, (same 2 (by decide)).trans top,
    recv, data, len, (same 25 (by decide)).trans ((abi 25 (by decide)).trans dst),
    mem.symm ▸ ctx, readable (by decide), ?_, run.mapped image ex.2, helpers.after run⟩
  intro i hi
  rw [mem, effect, constructedRipemd_digest _ i (hi.trans_le (Sha256.sha256_length key).le)]
  exact digest i hi

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
