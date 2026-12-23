import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRejectWeight

/-!
  # A concrete RV64 comparison and mismatch return for a null key

  Checked claims:
  * Every digest and comparison path admits a concrete sequence of service responses.
  * The mismatch trace ends with the original return address, restored registers and error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State} {sig hash : List UInt8} {flags : Flags}
variable {signature : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
open KeyHash (EmptyWriting EmptyFinalizing EmptyRipemdWriting EmptyRipemdFinalizing
  ripemdFinalized VectorAtCompare VectorCompared PairRemoved VectorAfterPair Decided)

/-- One choice of scratch for each call produces this digest from the
reached hash entry. All four calls share the same intermediate states. -/
def ZeroKeyReachedDigest [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature : Script.Token) (t out : State) : Prop :=
  ∃ x one z two v w u three y four,
    EmptyWriting sig hash signature.data [] (firstPtr signature.data) 0 (headers 4) 0 x (Eq t) ∧
    EmptyFinalizing sig hash signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 one x z (Eq t) ∧
    EmptyRipemdWriting sig hash signature.data [] (firstPtr signature.data) 0 (headers 4) 0
      one two x z v w u (Eq t) ∧
    EmptyRipemdFinalizing sig hash signature.data [] (firstPtr signature.data) 0 (headers 4) 0
      one two three x z v w u y (Eq t) ∧
    out = ripemdFinalized four y ∧
    NullDigestReturn flags signature.data [] (firstPtr signature.data) 0 (headers 4) 0 t out

/-- The digest and commitment publication are the exact states that
lead to this comparison reply and the equality decision. -/
def ZeroKeyReachedDecisionAt [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature : Script.Token)
    (s t out w u v : State) : Prop :=
  ∃ z call reply result,
    ZeroKeyReachedDigest flags sig hash signature t out ∧
    ZeroKeyCommitted flags hash signature.data s t out w z ∧
    CheckedTrace permissions z call ∧
    VectorAtCompare hash signature.data [] (firstPtr signature.data) 0
      (headers 4) call (lockingFrame flags s w) ∧
    Memcmp.Reply 20 call reply ∧ CheckedTrace permissions reply result ∧
    VectorCompared hash signature.data [] (firstPtr signature.data) 0
      (headers 4) result (lockingFrame flags s w) ∧
    PairRemoved (headers 4) result u ∧
    VectorAfterPair hash signature.data [] (firstPtr signature.data) 0
      (headers 4) u (lockingFrame flags s w) ∧
    Decided hash signature.data [] (firstPtr signature.data) 0 (headers 4) u v

/-- The hash return, commitment push, comparison and EQUALVERIFY
branch lie on one path from this exact locking invocation. -/
def ZeroKeyReachedDecision [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature : Script.Token) (s t u v : State) : Prop :=
  ∃ out w, ZeroKeyReachedDecisionAt flags sig hash signature s t out w u v

/-- Selecting one scratch value at each method call retains the digest
and publication states on the way to the actual decision. -/
theorem ZeroKeyDecisionThroughAt.witness [Core.CallerMemory (BitVec 64)]
    {next : State → State → State → State → Prop}
    (h : ZeroKeyDecisionThroughAt flags sig hash signature s t next) :
    ∃ out w u v,
      ZeroKeyReachedDecisionAt flags sig hash signature s t out w u v ∧
      next out w u v := by
  obtain ⟨x, first, one⟩ := h
  obtain ⟨z, second, two⟩ := one x.mem
  obtain ⟨a, b, writer, third, three⟩ := two z.mem
  obtain ⟨y, fourth, four⟩ := three writer.mem
  obtain ⟨digest, _, _, w, p, call, pushed, path, cmp, ⟨reply, allowed⟩, every⟩ := four y.mem
  obtain ⟨result, trace, seen, u, v, drop, pair, step, post⟩ := every reply allowed
  refine ⟨ripemdFinalized y.mem y, w, u, v, ?_, post⟩
  exact ⟨p, call, reply, result,
    ⟨x, x.mem, z, z.mem, a, b, writer, writer.mem, y, y.mem, first, second, third, fourth,
      rfl, digest⟩, pushed, path, cmp, allowed, trace, seen, drop, pair, step⟩

/-- Selecting one scratch value at each method call and a permitted
comparison reply reaches the continuation of the same invocation. -/
theorem ZeroKeyDecisionThrough.witness [Core.CallerMemory (BitVec 64)] {next : State → State → Prop}
    (h : ZeroKeyDecisionThrough flags sig hash signature s t next) :
    ∃ u v, ZeroKeyReachedDecision flags sig hash signature s t u v ∧
      next u v := by
  obtain ⟨out, w, u, v, seen, post⟩ := ZeroKeyDecisionThroughAt.witness
    (next := fun _ _ u v => next u v) h
  exact ⟨u, v, ⟨out, w, seen⟩, post⟩

/-- The checked call loads this transaction and input, then reaches
the commitment decision and the public return on one path. The flag
word, witness and checker are read back at the decision itself. -/
def ZeroKeyReturnedMismatch (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature : Script.Token) (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ s t u v out,
    ZeroKeyHashEntry flags sig hash signature s t ∧
    ZeroKeyReachedDecision flags sig hash signature s t u v ∧
    readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
    SavedZeroKey flags v.mem signature.data ∧
    WitnessView permissions v.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
    (readLE v.mem (r 14 + 20) 4).toNat = i ∧
    ZeroKeyMismatch flags hash signature.data s v out ∧
    ZeroKeyRejected flags signature.data out result

/-- One invocation of the installed caller runs through the hash,
comparison, interpreter return and final RET. The result is false
with error 11 and the caller's registers restored. -/
theorem ZeroKeyRejectsCommitment.witness
    (h : ZeroKeyRejectsCommitment flags tx i input coin hash signature false) :
    ∃ result, ZeroKeyReturnedMismatch flags tx i input coin hash signature result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨load, s, t, entry, path⟩ := h
  obtain ⟨u, v, branch, word, bit, copy, witness, body, index, out, result, failed, rejected, _⟩ :=
    path.witness
  refine ⟨result, ⟨load, s, t, u, v, out, entry, branch, word, bit,
    copy, witness, body, index, failed, rejected⟩, ?_⟩
  obtain ⟨_, _, _, _, _, pc, restored, no, status, _⟩ := rejected
  exact ⟨pc, restored, no, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
