import BtcLean.Impl.ISA.RV64.VerifyBackupCheckSig
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBound

/-!
  # The flagged RV64 call to EvalChecksig

  Preserve the selected verifier across the two outgoing pointers
  and the one-byte result initialization, then read both vectors.

  Checked claims:
  * The outgoing arguments leave both saved frames and the P2SH copy intact.
  * The reached helper receives the original operands and flag word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (AtSigCall Entered SigOperands SigContext sigMemory sigMemory_read)

omit supplied in
/-- The outgoing status, result pointer and result byte preserve both
sets of saved registers and the optional copy of the unlocking items. -/
theorem LockKept.sigSetup (m : Memory) : LockKept m (sigMemory m) := by
  constructor
  · intro off lo hi
    have below : DisjointRead (child sp) 16 (child sp + 1624) 120 := away (by decide)
    have above : DisjointRead (child sp + 202) 1 (child sp + 1624) 120 := away (by decide)
    have read := sigMemory_read m (below.field (off.toNat - 1624) 8 (by omega))
      (above.field (off.toNat - 1624) 8 (by omega))
    rw [BitVec.add_assoc, show (1624 : Word) = BitVec.ofNat 64 1624 from rfl,
      ← BitVec.ofNat_add, Nat.add_sub_of_le lo] at read
    simpa using read
  intro a n _ _ gap _
  exact sigMemory_read m (by simpa using gap.storeField 0 16 (by decide))
    (gap.storeField 202 1 (by decide))

/-- The original verifier supplies the outgoing error pointer.
The linked helper receives the two original vectors, the base script,
the checker and the same flags loaded from the interpreter frame. -/
theorem HashEntry.invoke
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (size : hash.length = 20)
    (start : Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ call, AtSigCall hash signature.data key.data ptr address array z call
        (lockingFrame flags s w) ∧
      SigOperands signature.data key.data ptr address call ∧
      SigContext call ((Spend.coreFlagWord flags).zeroExtend 64) ∧ LockKept w.mem call.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, status, _⟩ := h.lock.call
  obtain ⟨call, entry⟩ := start.invokeWith size
    (fun _ saved => saved.1.symm ▸ (show s.regs 16 = 0x4000 from status))
    (fun _ saved => ⟨saved.1, saved.2.trans (.sigSetup _)⟩)
  obtain ⟨_, _, _, caller, _⟩ := entry.active.caller
  have bits : SigContext call (registers flags 13) := entry.bind
  rw [(masks flags).1] at bits
  exact ⟨call, entry, entry.operands, bits, caller.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
