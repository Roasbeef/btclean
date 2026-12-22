import BtcLean.Impl.ISA.RV64.VerifyNullRejectWeight

/-!
  # A concrete RV64 comparison and mismatch return for OP_0

  Checked claims:
  * Every digest and comparison path admits a concrete sequence of service responses.
  * The mismatch trace ends with the original return address, restored registers and error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State} {sig hash : List UInt8} {flags : Flags}
  {array fresh : Word}
variable {key : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
open KeyHash (VectorWriting VectorFinalizing VectorRipemdWriting VectorRipemdFinalizing
  ripemdFinalized VectorAtCompare VectorCompared PairRemoved VectorAfterPair Decided)

/-- One choice of scratch for each call produces this digest from the
reached hash entry. All four calls share the same intermediate states. -/
def NullReachedDigest [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (key : Script.Token) (array fresh : Word) (t out : State) : Prop :=
  ∃ x one z two v w u three y four,
    VectorWriting sig hash [] key.data 0 (payload 1) array fresh x (Eq t) ∧
    VectorFinalizing sig hash [] key.data 0 (payload 1) array fresh one x z (Eq t) ∧
    VectorRipemdWriting sig hash [] key.data 0 (payload 1) array fresh
      one two x z v w u (Eq t) ∧
    VectorRipemdFinalizing sig hash [] key.data 0 (payload 1) array fresh
      one two three x z v w u y (Eq t) ∧
    out = ripemdFinalized four y ∧
    NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out

/-- The digest and commitment publication are the exact states that
lead to this comparison reply and the equality decision. -/
def NullReachedDecisionAt [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (key : Script.Token) (array fresh : Word)
    (s t out w u v : State) : Prop :=
  ∃ z call reply result,
    NullReachedDigest flags sig hash key array fresh t out ∧
    NullCommitted flags hash key.data array fresh s t out w z ∧
    CheckedTrace permissions z call ∧
    VectorAtCompare hash [] key.data 0 (payload 1) array call (lockingFrame flags s w) ∧
    Memcmp.Reply 20 call reply ∧ CheckedTrace permissions reply result ∧
    VectorCompared hash [] key.data 0 (payload 1) array result (lockingFrame flags s w) ∧
    PairRemoved array result u ∧
    VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w) ∧
    Decided hash [] key.data 0 (payload 1) array u v

/-- The hash return, commitment push, comparison and EQUALVERIFY
branch lie on one path from this exact locking invocation. -/
def NullReachedDecision [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (key : Script.Token) (array fresh : Word) (s t u v : State) : Prop :=
  ∃ out w, NullReachedDecisionAt flags sig hash key array fresh s t out w u v

/-- Selecting one scratch value at each method call retains the digest
and publication states on the way to the actual decision. -/
theorem NullDecisionThroughAt.witness [Core.CallerMemory (BitVec 64)]
    {next : State → State → State → State → Prop}
    (h : NullDecisionThroughAt flags sig hash key array fresh s t next) :
    ∃ out w u v,
      NullReachedDecisionAt flags sig hash key array fresh s t out w u v ∧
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
theorem NullDecisionThrough.witness [Core.CallerMemory (BitVec 64)] {next : State → State → Prop}
    (h : NullDecisionThrough flags sig hash key array fresh s t next) :
    ∃ u v, NullReachedDecision flags sig hash key array fresh s t u v ∧
      next u v := by
  obtain ⟨out, w, u, v, seen, post⟩ := NullDecisionThroughAt.witness
    (next := fun _ _ u v => next u v) h
  exact ⟨u, v, ⟨out, w, seen⟩, post⟩

/-- The checked call loads this transaction and input, then reaches
the commitment decision and the public return on one path. The flag
word, witness and checker are read back at the decision itself. -/
def NullReturnedMismatch (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (key : Script.Token) (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ array fresh s t u v out,
    NullHashEntry flags sig hash key array fresh s t ∧
    NullReachedDecision flags sig hash key array fresh s t u v ∧
    readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
    SavedNullPair flags v.mem key.data ∧
    WitnessView permissions v.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
    (readLE v.mem (r 14 + 20) 4).toNat = i ∧
    NullMismatch flags hash key.data s v out ∧
    NullRejected flags key.data array out result

/-- One invocation of the installed caller runs through the hash,
comparison, interpreter return and final RET. The result is false
with error 11 and the caller's registers restored. -/
theorem NullRejectsCommitment.witness
    (h : NullRejectsCommitment flags tx i input coin hash key false) :
    ∃ result, NullReturnedMismatch flags tx i input coin hash key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨load, array, fresh, s, t, entry, path⟩ := h
  obtain ⟨u, v, branch, word, bit, copy, witness, body, index, out, result, failed, rejected, _⟩ :=
    path.witness
  refine ⟨result, ⟨load, array, fresh, s, t, u, v, out, entry, branch, word, bit,
    copy, witness, body, index, failed, rejected⟩, ?_⟩
  obtain ⟨_, _, _, _, _, pc, restored, no, status, _⟩ := rejected
  exact ⟨pc, restored, no, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
