import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Impl.ISA.X86.VerifyStackRefused

/-!
  # P2PK through Bitcoin Core's VerifyScript on x86-64

  The unlocking script pushes one signature. The locking script pushes a key
  and runs OP_CHECKSIG. This module joins the linked verifier and interpreter
  around the call of EvalChecksig.

  Checked claims:
  * EvalChecksig gets the signature, the key and the whole locking script.
  * Every return of EvalChecksig leads to a return of VerifyScript.
  * If EvalChecksig gives the reference rule's answer, then the verdict is
    that of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open Core.SequencePool (headers)
open KeyHash (flagMemory flagRegisters)
open Spend (KeyScript PushSequence checkSigAnswer inputSpend)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {flags : Script.Flags} {sig pk : List UInt8} {signature key : Script.Token} {p : Word}
  {m : Memory} {s t c z u w result : State} {empty : Bool} {next capacity : Nat}
  {answer : Except Script.ScriptError Bool}

/-- The helper's return `w` with this answer. The state `c` is the one after
OP_CHECKSIG was read. -/
def Replied (answer : Except Script.ScriptError Bool) (c w : State) : Prop :=
  match answer with
  | .error _ => Refusal c w
  | .ok ok => Reply ok c w

/-- The run from the helper's return `w` to the return of VerifyScript. -/
def Returned (flags : Script.Flags) (signature key : Script.Token) (p : Word) (next : Nat)
    (empty : Bool) (answer : Except Script.ScriptError Bool) (w result : State) : Prop :=
  match answer with
  | .error _ => Refused flags [(p, signature.data)] signature.data key.data
      p (Core.SequencePool.payload 1) next
      key.data.length w result
  | .ok ok => Answered flags [(p, signature.data)] signature.data key.data
      p (Core.SequencePool.payload 1) next
      key.data.length ok empty w result

/-- A P2PK spend through the linked verifier. The states are the return of
the unlocking script, the call for the locking script, the read of
OP_CHECKSIG, its handler and the helper's entry. -/
structure KeyRun (flags : Script.Flags) (m : Memory) (sig pk : List UInt8)
    (signature key : Script.Token) (empty : Bool) (p : Word) (capacity next : Nat)
    (t s c z u : State) : Prop where
  /-- The unlocking script has left the signature on the stack. -/
  pushed : Pushed flags sig pk [signature] capacity [(p, signature.data)] m empty t
  /-- The verifier copies the stack if P2SH is active and calls again. -/
  joined : ∃ j, Joined flags capacity [(p, signature.data)] (flagMemory m empty sig pk) t j ∧
    CheckedTrace permissions j s
  /-- The locking script's interpreter starts with that stack. -/
  lock : Lock flags pk capacity [(p, signature.data)] (flagMemory m empty sig pk) s
  /-- The locking script pushes the key and reaches OP_CHECKSIG. -/
  handled : Handled flags pk key capacity [(p, signature.data)] next s c z
  /-- The handler calls the helper with both operands. -/
  call : AtCheckSig flags pk signature.data key.data p (Core.SequencePool.payload 1) next s z u
  /-- Whatever the helper answers, the verifier returns. -/
  every : ∀ answer w, Replied answer c w →
    ∃ result, Returned flags signature key p next empty answer w result

/-- One push of at most 520 bytes fits the page of the unlocking script. -/
theorem pushShort (seq : PushSequence sig [signature]) : sig.length ≤ 3840 := by
  have some : sig ≠ [] := fun nil => by cases seq.nil_iff.mp nil
  have sbound := (seq.bounds signature (by simp)).2
  obtain ⟨op, more, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨head, rest, others, same, first, _, _, last⟩ := seq.read
  obtain ⟨rfl, nil⟩ := List.cons.inj same
  obtain rfl := last.nil_iff.mpr nil.symm
  have width := (Script.Token.read_consumes first).2.2.2
  unfold Script.Token.byteSize Script.Token.lengthFieldSize at width
  simp only [List.length_cons, List.length_nil] at width ⊢
  split_ifs at width <;> omega

/-- Every P2PK input reaches the helper, and the verifier returns from there. -/
theorem keyRun (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : PushSequence sig [signature]) (lock : KeyScript pk key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true) :
    ∃ p capacity next t s c z u,
      KeyRun flags m sig pk signature key empty p capacity next t s c z u := by
  have small := lock.length_le.trans (by decide : 526 ≤ 10000)
  have sbound := (seq.bounds signature (by simp)).2
  have spos := (seq.bounds signature (by simp)).1
  have kbound := lock.2.2.2
  obtain ⟨tail, rfl, read⟩ := lock.read
  have some : sig ≠ [] := fun nil => by cases seq.nil_iff.mp nil
  have short := pushShort seq
  obtain ⟨capacity, items, t, j, s, pushed, joined, path, atLock⟩ :=
    StackBackup.lock (pk := key.opcode :: tail) m empty flags seq some short (by simp) small
  obtain ⟨⟨p, data⟩, rest, rfl, same, done⟩ := List.map_eq_cons_iff.mp pushed.order
  obtain rfl := List.map_eq_nil_iff.mp done
  change data = signature.data at same
  subst same
  have fits : Sized [(p, signature.data)] := by simpa [Sized] using ⟨spos, sbound⟩
  obtain ⟨next, c, z, handled⟩ := atLock.handled pushed.earlier (by simp) pushed.few small read
    keyed kbound
  obtain ⟨u, call⟩ := atLock.checkSig handled
  refine ⟨p, capacity, next, t, s, c, z, u, pushed, ⟨j, joined, path⟩, atLock, handled, call, ?_⟩
  intro answer w back
  cases answer with
  | error e => exact atLock.refuse handled small fits read keyed kbound pushed.earlier back
  | ok ok => exact atLock.answer handled small fits read keyed kbound combo back

/-- The verdict that the answer and the witness rule give. -/
def accepts (flags : Script.Flags) (empty : Bool) (answer : Except Script.ScriptError Bool) :
    Bool :=
  Spend.passes answer && (!flags.witness || empty)

/-- The status word for this answer: success, EVAL_FALSE, SIG_DER or
WITNESS_UNEXPECTED. -/
def answerStatus (flags : Script.Flags) (empty : Bool)
    (answer : Except Script.ScriptError Bool) : BitVec 32 :=
  match answer with
  | .error _ => 23
  | .ok false => 2
  | .ok true => if flags.witness && !empty then 42 else 0

/-- The caller reads the verdict and the status and finds its registers. -/
theorem Returned.readback (h : Returned flags signature key p next empty answer w result) :
    result.pc = 0x5000 ∧ result.fsBase = 0x6000 ∧
      GetOp.Restored (flagRegisters flags) result.regs ∧
      result.regs 0 = (if accepts flags empty answer then 1 else 0) ∧
      (readLE result.mem (registers 9) 4).truncate 32 = answerStatus flags empty answer := by
  unfold Returned at h
  rcases answer with error | ok
  · obtain ⟨_, _, done⟩ := h
    exact ⟨done.pc, done.tls, done.regs, by
      simpa [accepts, Spend.passes, Verify.answer] using done.verdict, by
      simpa [answerStatus] using done.status⟩
  obtain ⟨_, _, _, _, _, _, done⟩ := h
  refine ⟨done.pc, done.tls, done.regs, done.verdict.trans ?_, done.status.trans ?_⟩
  · cases ok <;> cases empty <;> cases on : flags.witness <;>
      simp [accepts, Spend.passes, Verify.answer, on]
  cases ok <;> cases empty <;> cases on : flags.witness <;>
    simp [answerStatus, pushStatus, finalCode, on]

/-- With the reference rule's answer from EvalChecksig, Bitcoin Core on
x86-64 agrees with the Script rule for every P2PK spend with one nonempty
push and a key of 1 to 520 bytes. RAX is one exactly if `scriptCheck`
accepts. -/
theorem KeyRun.agree (m : Memory) (flags : Script.Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true) :
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let empty := (tx.inputWitness i).isEmpty
    let answer := checkSigAnswer flags (inputSpend coins i tx) .base pk signature.data key.data
    ∃ p capacity next t s c z u,
      KeyRun flags m sig pk signature key empty p capacity next t s c z u ∧
      ∀ w, Replied answer c w →
        (∃ result, Returned flags signature key p next empty answer w result) ∧
        ∀ result, Returned flags signature key p next empty answer w result →
          result.pc = 0x5000 ∧ result.fsBase = 0x6000 ∧
          GetOp.Restored (flagRegisters flags) result.regs ∧
          result.regs 0 = (if Script.scriptCheck flags coins i tx then 1 else 0) ∧
          (readLE result.mem (registers 9) 4).truncate 32 = answerStatus flags empty answer := by
  intro sig pk empty answer
  obtain ⟨p, capacity, next, t, s, c, z, u, run⟩ := keyRun m empty flags seq lock keyed combo
  refine ⟨p, capacity, next, t, s, c, z, u, run, fun w back => ⟨run.every answer w back,
    fun result done => ?_⟩⟩
  have rule : Script.scriptCheck flags coins i tx = accepts flags empty answer :=
    Spend.scriptCheck_pubKey flags ordered selected spent seq.dataPushes lock
  rw [rule]
  exact done.readback

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
