import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPass
import BtcLean.Impl.ISA.RV64.VerifyBackupSigCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignature

/-!
  # The RV64 EvalChecksig call with an empty key

  Both vector headers are live. Their payloads may have length
  zero, so only the signature needs a conditional readability proof.

  Checked claims:
  * The actual call carries the two vector headers, script bounds,
    status pointer, checker and original flags. The caller retains
    both saved frames and its conditional stack copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

open Core.SequencePool (headers payload)
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call y result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {op : UInt8} {flags : Flags}

/-- The helper receives the two actual operand headers. A zero-length
range needs no readable payload byte. -/
theorem zeroKeyOperands
    (entry : VectorAtSigCall hash xs [] (firstPtr xs) 0 (headers 4) z call
      (lockingFrame flags s w)) : KeyHash.SigOperands xs [] (firstPtr xs) 0 call := by
  obtain ⟨contents, backed, slots⟩ := entry.active.store.contents
  have args := entry.args.2.2.2.2.1
  have readable : Span permissions.readable (firstPtr xs) xs.length := by
    by_cases pos : 0 < xs.length
    · exact (backed.head pos).1.2.1
    have zero : xs.length = 0 := by omega
    rw [zero]
    exact ⟨Nat.le_of_lt (firstPtr xs).isLt, fun _ h => nomatch h⟩
  unfold KeyHash.SigOperands
  rw [args.1, args.2.1]
  exact ⟨by simpa using slots.1.2.1.field 0 24 (by decide),
    slots.1.2.1.field 24 24 (by decide), contents.head, contents.tail.head,
    readable, ⟨by decide, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩

/-- The call to EvalChecksig has the original input vectors, selected
engine flags and restored caller facts at its actual helper entry. -/
structure ZeroKeySigCall (flags : Flags) (hash xs : List UInt8) (s w z call : State) : Prop where
  /-- The dispatcher reaches the linked helper with the exact two operands. -/
  entry : VectorAtSigCall hash xs [] (firstPtr xs) 0 (headers 4) z call (lockingFrame flags s w)
  /-- Both operand headers and all bytes of any signature are readable. -/
  operands : KeyHash.SigOperands xs [] (firstPtr xs) 0 call
  /-- The helper receives the checked flags, base version and actual checker. -/
  context : SigContext call ((Spend.coreFlagWord flags).zeroExtend 64)
  /-- The locking interpreter and parent retain their saved frames. -/
  saved : ZeroKeyReturnState flags xs s call.mem
  /-- All protected fields survive from the digest publication. -/
  kept : LockKept w.mem call.mem

/-- The original dispatch follows the matched commitment to the linked
signature helper with both headers and the full caller state. -/
theorem ZeroKeyHashEntry.invoke
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20)
    (pub : ZeroKeyPublished flags hash signature.data s t out w)
    (start : VectorEntered hash [(firstPtr signature.data, signature.data), (0, [])] (headers 4)
      4 4 (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ call, ZeroKeySigCall flags hash signature.data s w z call := by
  obtain ⟨_, _, _, _, _, _, _, _, status, _⟩ := h.lock.call
  obtain ⟨call, entry⟩ := start.invokeWith size
    (fun _ saved => saved.1.symm ▸ (show s.regs 16 = 0x4000 from status))
    (fun _ saved => ⟨saved.1, saved.2.trans (.sigSetup _)⟩)
  obtain ⟨_, _, _, caller, _⟩ := entry.active.caller
  have bits : SigContext call (registers flags 13) := entry.bind
  rw [(masks flags).1] at bits
  exact ⟨call, entry, zeroKeyOperands entry, bits,
    h.returnState (v := call) seq pub caller.2, caller.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
