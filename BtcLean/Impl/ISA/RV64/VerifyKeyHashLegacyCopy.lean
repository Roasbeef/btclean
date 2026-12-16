import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyReturn

/-!
  # RV64 missing-output SINGLE copy

  The linked code loads a relocated pointer and calls memcpy through
  the same resolved stub used by the public key copy. Its only write
  is a snapshot of the 32 source bytes at the caller's destination.

  Checked claims:
  * The call has the exact destination, source, length and return link.
  * The service returns to the instruction immediately following the call.
  * The jump after the copy reaches the common guard check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

/-- The caller reserves 32 bytes directly above the local signature header. -/
def hashResult : Word := deleteFrame + 32

/-- The constant branch loads the linked source and requests exactly
32 bytes, preserving the frame and both platform registers. -/
theorem legacyCopyCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (slot : readLE m coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase)
    (dst : r 10 = hashResult) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 1278, r, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = coreRV64SignatureHashBase + 1298 ∧
      t.regs 10 = hashResult ∧ t.regs 11 = coreRV64LegacyOneBase ∧ t.regs 12 = 32 ∧
      t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.mem = m) := by
  rv_window mapped ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  exact ⟨_, .refl, rfl, rfl, dst, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At the linked return site, the service reads the pinned source
and writes its snapshot to the caller's result buffer. -/
theorem legacyCopyReply (pc : s.pc = 0x5700)
    (link : s.regs 1 = coreRV64SignatureHashBase + 1298) (top : s.regs 2 = hashFrame)
    (dst : s.regs 10 = hashResult) (src : s.regs 11 = coreRV64LegacyOneBase)
    (len : s.regs 12 = 32) : respond s = some (move s) := by
  rw [respond, pc, link, top, dst, src, len]
  rfl

/-- The instruction after the resolved copy rejoins the common epilogue
without altering memory or the stack and platform registers. -/
theorem legacyCopyResume
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 1298, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 788 ∧ t.mem = m ∧
      t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
