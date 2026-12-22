import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdLinks

/-!
  # Core RV64 reaches RIPEMD-160 Write

  The constructor returns through the live canary and link.
  It preserves both the pending SHA digest and the address
  reserved for the final output.

  Checked claims:
  * The 32 input bytes equal the independent SHA-256 digest.
  * The input and receiver occupy separate accessible ranges.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The reached Write receives the saved SHA digest, a fresh RIPEMD
receiver and the exact 32-byte length. The destination remains in s9. -/
def RipemdWriting (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (one two : Memory) (x z v w u : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop :=
  RipemdEntry sig hash signature key ptr address array fresh one two x z v start ∧
  RipemdInitialized v w ∧ CheckedTrace permissions w u ∧ u.mem = w.mem ∧
  (∀ j, j ∉ [1, 10, 11, 12] → u.regs j = w.regs j) ∧
  u.pc = coreRV64Ripemd160WriteBase ∧ u.regs 1 = coreRV64EvalScriptBase + 13064 ∧
  u.regs 2 = child sp ∧ u.regs 10 = ripemdReceiver ∧ u.regs 11 = intermediate ∧
  u.regs 12 = 32 ∧ u.regs 25 = reader 20 ∧
  Core.Ripemd.Initial u.mem ripemdReceiver ∧ Span permissions.readable intermediate 32 ∧
  (∀ i (hi : i < (Sha256.sha256 key).length),
    u.mem (intermediate + word i) = (Sha256.sha256 key)[i].toBitVec) ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript u.mem ∧ HashText u.mem

omit supplied in
/-- Constructor writes miss the SHA digest. -/
theorem constructedRipemd_digest (m : Memory) (i : Nat) (hi : i < 32) :
    constructedRipemd m (intermediate + word i) = m (intermediate + word i) := by
  have small : Scan.Framed m (constructedRipemd m) (child sp + -32) 1280 := by
    intro a n gap
    exact constructedRipemd_read _ (by simpa using gap.storeField 0 32 (by decide))
      (gap.storeField 1184 96 (by decide))
  exact small.byte (away (by decide)) hi

/-- The checked constructor and caller reach Write with the exact
SHA-256 temporary as the argument and a zero initial count. -/
theorem RipemdEntry.write (entry : RipemdEntry sig hash signature key ptr address array fresh
    one two x z v start) :
    ∃ w u, RipemdWriting sig hash signature key ptr address array fresh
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
