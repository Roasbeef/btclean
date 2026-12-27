import BtcLean.Impl.ISA.X86.CheckSigLinkedHelper
import BtcLean.Impl.ISA.X86.VerifyStackSpending

/-!
  # P2PK on Bitcoin Core for x86-64

  The unlocking script pushes a signature and the locking script is a key
  push followed by OP_CHECKSIG. The run of VerifyScript around EvalChecksig
  is joined with the run of EvalChecksig itself.

  Checked claims:
  * Every P2PK input reaches EvalChecksig, and the linked helper returns the
    answer of the reference rule to the interpreter.
  * From there VerifyScript returns. RAX is one exactly if `scriptCheck`
    accepts, and the status word matches the rule.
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

open Core.SequencePool (headers)
open Core.SecpParse (Faithful)
open Secp256k1 (Point)
open KeyHash (flagRegisters)
open Spend (KeyScript PushSequence checkSigAnswer inputSpend)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {signature key : Script.Token} {H : Heap (Data permissions)} {lib : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- What the caller of VerifyScript observes at the state `result`. -/
def Agrees (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (empty : Bool) (answer : Except Script.ScriptError Bool) (result : State) : Prop :=
  result.pc = 0x5000 ∧ result.fsBase = 0x6000 ∧
    GetOp.Restored (flagRegisters flags) result.regs ∧
    result.regs 0 = (if Script.scriptCheck flags coins i tx then 1 else 0) ∧
    (readLE result.mem (registers 9) 4).truncate 32 = answerStatus flags empty answer

/-- At the call the linked helper returns the reference rule's answer. -/
theorem KeyRun.served {flags : Script.Flags} {p : Word} {capacity next : Nat}
    {t s c z u : State}
    (run : KeyRun flags (Core.Legacy.image tx.body i coin) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val signature key (tx.inputWitness i).isEmpty p capacity next
      t s c z u) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : PushSequence input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (heap : lib.Covers (heapLibrary H)) (sha : lib.Covers (CoreSha.library permissions))
    (secp : lib.Covers (secpLibrary permissions encode pair)) (faithful : Faithful encode pair)
    (held : Reserved H u.mem) (room : H.room u.mem 21) :
    Served permissions lib (Replied (checkSigAnswer flags (inputSpend coins i tx) .base
      coin.output.scriptPubKey.code.val signature.data key.data) c) u := by
  have small := lock.length_le.trans (by decide : 526 ≤ 10000)
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have early := run.pushed.earlier.append (data := key.data) (by simp) lock.2.2.2
  have request := run.call.request run.lock small run.handled.most early
    (seq.bounds signature (by simp)).2 held (k := 0 + 21) room
  have spending := run.call.spending (lib := lib) (ctx := inputSpend coins i tx) (coin := coin)
    run.lock (pushShort seq) small limits valid amount held
  refine CheckSig.checkSig heap sha secp faithful request spending fun v done => ?_
  rw [Script.CheckContext.spendChecker_plain rfl] at done
  exact .done (replied done held run.call run.handled.mem)

/-- Bitcoin Core on x86-64 agrees with the Script rule for every P2PK spend
with one nonempty push and a key of 1 to 520 bytes. The library stands for
the storage functions, SHA-256 and libsecp256k1. The storage functions keep
their hands off the caller's memory and grant 21 requests. -/
theorem agree_pubKey (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (heap : lib.Covers (heapLibrary H)) (sha : lib.Covers (CoreSha.library permissions))
    (secp : lib.Covers (secpLibrary permissions encode pair)) (faithful : Faithful encode pair) :
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let empty := (tx.inputWitness i).isEmpty
    let answer := checkSigAnswer flags (inputSpend coins i tx) .base pk signature.data key.data
    ∃ p capacity next t s c z u,
      KeyRun flags (Core.Legacy.image tx.body i coin) sig pk signature key empty p capacity next
        t s c z u ∧
      (Reserved H u.mem → H.room u.mem 21 → Served permissions lib (Replied answer c) u) ∧
      ∀ w, Replied answer c w →
        (∃ result, Returned flags signature key p next empty answer w result) ∧
        ∀ result, Returned flags signature key p next empty answer w result →
          Agrees flags coins i tx empty answer result := by
  intro sig pk empty answer
  obtain ⟨p, capacity, next, t, s, c, z, u, run, back⟩ :=
    KeyRun.agree (Core.Legacy.image tx.body i coin) flags ordered selected spent seq lock keyed
      combo
  exact ⟨p, capacity, next, t, s, c, z, u, run, run.served limits selected seq lock amount heap
    sha secp faithful, back⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
