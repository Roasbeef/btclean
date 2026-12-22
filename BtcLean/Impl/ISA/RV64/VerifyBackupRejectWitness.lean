import BtcLean.Impl.ISA.RV64.VerifyBackupRejectWeight

/-!
  # A public witness for RV64 commitment failure

  The universal comparison continuation includes a real request and a
  permitted reply. Choose one scratch value per hash call and use that
  reply to exhibit the interpreter return and final caller registers.

  Checked claims:
  * Every checked decision path admits a pair of reached states.
  * The universal rejection supplies an actual public RET with error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

variable {signature key : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}

open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  AtCompare Compared PairRemoved AfterPair Decided)

/-- One choice of scratch for each call produces this digest from the
reached hash entry. All four calls share the same intermediate states. -/
def ReachedDigest [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature key : Script.Token) (ptr address array fresh : Word) (t out : State) : Prop :=
  ∃ x one z two v w u three y four,
    Writing sig hash signature.data key.data ptr address array fresh x (Eq t) ∧
    Finalizing sig hash signature.data key.data ptr address array fresh one x z (Eq t) ∧
    RipemdWriting sig hash signature.data key.data ptr address array fresh
      one two x z v w u (Eq t) ∧
    RipemdFinalizing sig hash signature.data key.data ptr address array fresh
      one two three x z v w u y (Eq t) ∧
    out = ripemdFinalized four y ∧
    DigestReturn flags signature.data key.data ptr address array fresh t out

/-- The digest and commitment publication are the exact states that
lead to this comparison reply and the equality decision. -/
def ReachedDecisionAt [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature key : Script.Token) (ptr address array fresh : Word)
    (s t out w u v : State) : Prop :=
  ∃ z call reply result,
    ReachedDigest flags sig hash signature key ptr address array fresh t out ∧
    Committed flags hash signature.data key.data ptr address array fresh s t out w z ∧
    CheckedTrace permissions z call ∧
    AtCompare hash signature.data key.data ptr address array call (lockingFrame flags s w) ∧
    Memcmp.Reply 20 call reply ∧ CheckedTrace permissions reply result ∧
    Compared hash signature.data key.data ptr address array result (lockingFrame flags s w) ∧
    PairRemoved array result u ∧
    AfterPair hash signature.data key.data ptr address array u (lockingFrame flags s w) ∧
    Decided hash signature.data key.data ptr address array u v

/-- The hash return, commitment push, comparison and EQUALVERIFY
branch lie on one path from this exact locking invocation. -/
def ReachedDecision [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature key : Script.Token) (ptr address array fresh : Word) (s t u v : State) : Prop :=
  ∃ out w, ReachedDecisionAt flags sig hash signature key ptr address array fresh s t out w u v

/-- Selecting one scratch value at each method call retains the digest
and publication states on the way to the actual decision. -/
theorem DecisionThroughAt.witness [Core.CallerMemory (BitVec 64)]
    {next : State → State → State → State → Prop}
    (h : DecisionThroughAt flags sig hash signature key ptr address array fresh s t next) :
    ∃ out w u v,
      ReachedDecisionAt flags sig hash signature key ptr address array fresh s t out w u v ∧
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
theorem DecisionThrough.witness [Core.CallerMemory (BitVec 64)] {next : State → State → Prop}
    (h : DecisionThrough flags sig hash signature key ptr address array fresh s t next) :
    ∃ u v, ReachedDecision flags sig hash signature key ptr address array fresh s t u v ∧
      next u v := by
  obtain ⟨out, w, u, v, seen, post⟩ := DecisionThroughAt.witness
    (next := fun _ _ u v => next u v) h
  exact ⟨u, v, ⟨out, w, seen⟩, post⟩

/-- The checked call loads this transaction and input, then reaches
the commitment decision and the public return on one path. The flag
word, witness and checker are read back at the decision itself. -/
def ReturnedMismatch (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t u v out,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    ReachedDecision flags sig hash signature key ptr address array fresh s t u v ∧
    readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
    SavedPair flags v.mem signature.data key.data ∧
    WitnessView permissions v.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
    (readLE v.mem (r 14 + 20) 4).toNat = i ∧
    Mismatch flags hash signature.data key.data s v out ∧
    Rejected flags signature.data key.data ptr address array out result

/-- One invocation of the installed caller runs through the hash,
comparison, interpreter return and final RET. The result is false
with error 11 and the caller's registers restored. -/
theorem RejectsCommitment.witness
    (h : RejectsCommitment flags tx i input coin hash signature key false) :
    ∃ result, ReturnedMismatch flags tx i input coin hash signature key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨load, ptr, address, array, fresh, s, t, entry, path⟩ := h
  obtain ⟨u, v, branch, word, bit, copy, witness, body, index, out, result, failed, rejected, _⟩ :=
    path.witness
  refine ⟨result, ⟨load, ptr, address, array, fresh, s, t, u, v, out, entry, branch, word, bit,
    copy, witness, body, index, failed, rejected⟩, ?_⟩
  obtain ⟨_, _, _, _, _, pc, restored, no, status, _⟩ := rejected
  exact ⟨pc, restored, no, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
