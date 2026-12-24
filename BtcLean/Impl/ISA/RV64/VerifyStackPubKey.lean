import BtcLean.Impl.ISA.RV64.VerifyStackSingle
import BtcLean.Impl.ISA.RV64.VerifyStackRefused
import BtcLean.Impl.ISA.RV64.VerifyStackWitness
import BtcLean.Impl.ISA.Spend.ScriptCodeKept
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Script.Interpreter.Skip

/-!
  # P2PK through Bitcoin Core's VerifyScript on RV64

  The unlocking script pushes one signature. The locking script pushes a key
  and runs OP_CHECKSIG. This module joins the linked verifier, interpreter
  and signature helper from the first call to the return.

  Checked claims:
  * The helper gets the signature, the key and the whole locking script.
  * Its answer is the reference rule's answer for the script code.
  * Every decision and every refusal lead to a return of VerifyScript.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open SequencePool (headers reader signatureBuffer Earlier)
open Verify
open VerifyWitness (sp)
open VerifySequenceFixture (live)
open VerifySequencePool (permissions)
open KeyHash (StackRoom BeforeBuffer deleteScratch)
open VerifySplitFixture.ScriptCheck (Prepared Answers BadEncoding Decided)
open Flagged (registers)
open Core.Legacy (caller)
open Core.SecpParse (Faithful)
open BtcLean.Secp256k1 (Point)
open Spend (KeyScript PushSequence checkSigAnswer inputSpend)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin} {flags : Flags}
  {sig pk : List UInt8} {signature key : Script.Token} {p q buffer : Word}
  {t z u v w result : State} {signed : BtcLean.Script} {empty : Bool}
  {answer : Except Script.ScriptError Bool}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64} {cap : Nat}

/-- The array has two slots and the reader's buffer holds the key. -/
abbrev keyRoom (cap : Nat) : StackRoom (BitVec 64) := ⟨2, reader cap, cap, by decide, by decide⟩

/-- Everything that the interpreter holds lies below the helper's buffer. -/
theorem keySpace (early : Earlier live [(p, signature.data), (q, key.data)])
    (bound : cap ≤ 520) :
    BeforeBuffer (room := keyRoom cap) p q (headers 2) signature.data key.data := by
  have held := (early.reserve bound).array (by decide : 2 ≤ 2000)
  intro x hx
  have below := held x hx
  change x.toNat < 0x4000000 + 1024 * 2 ∨
    0x4200000 ≤ x.toNat ∧ x.toNat < 0x4500000 at below
  change x.toNat < 0x4600000
  omega

/-- The run from the helper's return `w` to the return of VerifyScript. -/
def Returned (flags : Flags) (signature key : Script.Token) (p q : Word) (empty : Bool)
    (u v : State) (answer : Except Script.ScriptError Bool) (w result : State) : Prop :=
  letI := keyRoom key.data.length
  match answer with
  | .error _ => BadEncoding flags signature.data u.regs v w ∧
      Refused flags [(p, signature.data)] signature.data key.data p q key.data.length w result
  | .ok ok => (∃ x y, Scan.Framed v.mem x.mem deleteScratch 336 ∧ Decided ok u.regs x y w) ∧
      Answered flags [(p, signature.data)] signature.data key.data p q key.data.length ok empty
        w result

/-- A P2PK spend through the linked verifier. The states are the call for
the locking script, the opcode handler, the helper's entry and the point
where the helper has built its script code. -/
structure KeyRun (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (tx : Tx) (i : Nat) (coin : Coin) (signed : BtcLean.Script)
    (sig pk : List UInt8) (signature key : Script.Token) (empty : Bool) (p q buffer : Word)
    (t z u v : State) (answer : Except Script.ScriptError Bool) : Prop where
  /-- The unlocking script has left the signature on the stack. -/
  lock : AtLock (supplied := witnessed tx i coin empty) flags sig pk [signature] (headers 1) 1
    [(p, signature.data)] t
  /-- The locking script pushes the key and reaches OP_CHECKSIG. -/
  handled : Handled [(p, signature.data)] (headers 1) 1 pk key 172 (headers 2) q 2 t z
  /-- The handler calls the helper with both operands. -/
  call : AtCheckSig (supplied := witnessed tx i coin empty) (room := keyRoom key.data.length) pk
    signature.data key.data p q (headers 2) flags z u
  /-- The helper has removed the signature from its copy of the script. -/
  prepared : Prepared (supplied := caller tx i coin) (room := keyRoom key.data.length) pk
    signature.data key.data p q (headers 2) buffer u v (flagFrame flags)
  /-- Under every admitted reply of the services the helper's answer is this one. -/
  answers : Answers encode compact flags tx i signed signature.data key.data u.regs v answer
  /-- Whatever state the helper returns with, the verifier returns. -/
  every : ∀ w, (match answer with
      | .error _ => BadEncoding flags signature.data u.regs v w
      | .ok ok => ∃ x y, Scan.Framed v.mem x.mem deleteScratch 336 ∧ Decided ok u.regs x y w) →
    ∃ result, Returned flags signature key p q empty u v answer w result

/-- The reference rule's answer decides which run the binary takes. -/
theorem keyRun (flags : Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : PushSequence sig [signature]) (lock : KeyScript pk key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true) (rep : Faithful encode compact)
    (spent : List TxOut) (empty : Bool) :
    ∃ signed p q buffer t z u v,
      signed.code.val = Script.ecdsaScriptCode .base pk signature.data ∧
      KeyRun encode compact flags tx i coin signed sig pk signature key empty p q buffer t z u v
        (checkSigAnswer flags ⟨spent, i, tx⟩ .base pk signature.data key.data) := by
  have small := lock.length_le.trans (by decide : 526 ≤ 10000)
  have plain := lock.noTemplates
  have member : (⟨0xac, []⟩ : Script.Token) ∈ Script.Token.readAll pk := by
    rw [lock.2.1]
    simp
  have sbound := (seq.bounds signature (by simp)).2
  have spos := (seq.bounds signature (by simp)).1
  have kbound := lock.2.2.2
  have clean := lock.clean
  obtain ⟨tail, rfl, read⟩ := lock.read
  have size : (0x10000 : Word) + Tokenizer.word key.byteSize + 1 =
      0x10000 + Tokenizer.word (key.opcode :: tail).length := by
    have consumed := (Script.Token.read_consumes read).2.2.2
    rw [List.length_singleton] at consumed
    rw [← consumed, Tokenizer.word, Tokenizer.word]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let _ := keyRoom key.data.length
  let _ := witnessed tx i coin empty
  obtain ⟨op, more, rfl⟩ := List.exists_cons_of_ne_nil
    (show sig ≠ [] from fun nil => by cases seq.nil_iff.mp nil)
  have short : (op :: more).length ≤ 3840 := by
    obtain ⟨head, rest, others, same, first, _, _, last⟩ := seq.read
    obtain ⟨rfl, nil⟩ := List.cons.inj same
    obtain rfl := last.nil_iff.mpr nil.symm
    have width := (Script.Token.read_consumes first).2.2.2
    unfold Script.Token.byteSize Script.Token.lengthFieldSize at width
    simp only [List.length_cons, List.length_nil] at width ⊢
    split_ifs at width <;> omega
  obtain ⟨array, capacity, items, s, first⟩ :=
    Flagged.unlock (pk := key.opcode :: tail) flags seq short (by simp) small
  obtain ⟨t, atLock⟩ := StackBackup.lock first seq (by simp) small
  obtain ⟨_, before, place, _, _⟩ := atLock.inherited seq (by simp) small
  obtain ⟨p, rfl, rfl⟩ := atLock.single
  subst place
  obtain ⟨fresh, q, slots, z, handled⟩ := atLock.handled seq (by simp) small read
    (Script.Interpreter.Token.read_of_lt (by decide) []) keyed kbound (by simp)
    (by decide) (by decide)
  obtain ⟨rfl, rfl, _, early⟩ := handled.layout rfl before rfl (by simp) kbound
  obtain ⟨⟨_, _, c, _, _, _, _, at', opcode, change, held⟩, site⟩ := id handled
  obtain ⟨u, call⟩ := atLock.checkSig small (by simp) at' early rfl (Nat.le_refl 2)
    (show 2 ≤ 2000 by decide) spos change held site
  have start : Eval.Dup.LoopRegs c.regs z.regs := by
    intro j hj
    refine held.2.2 j ?_ (fun no => absurd no (by decide))
    clear * - hj
    revert j
    decide
  have even : u.regs 1 &&& ~~~1 = u.regs 1 := by rw [call.link]; decide
  have pure := call.bare
  obtain ⟨signed, code, buffer, v, prepared, answers⟩ := ScriptCheck.checkSig (spent := spent)
    (ctx := flagFrame flags) (AtCheckSig.call (supplied := caller tx i coin) pure) rfl rep
    limits selected clean
    (Spend.scriptCode_pos sbound member) (keySpace early kbound) sbound keyed kbound even
  refine ⟨signed, p, q, buffer, t, z, u, v, code, atLock, handled, call, prepared, answers, ?_⟩
  have view := (Flagged.witness (Core.Legacy.image tx.body i coin) empty flags (op :: more)
    small).2.2.2
  have fits : Sized [(p, signature.data)] := by simpa [Sized] using ⟨spos, sbound⟩
  have store := operands at' atLock.call.2.2.1 (Nat.le_refl 2)
    (show 2 ≤ 2000 by decide) spos
  generalize checkSigAnswer flags ⟨spent, i, tx⟩ .base (key.opcode :: tail) signature.data
    key.data = answer
  intro w back
  cases answer with
  | error e =>
    have refused := (AtCheckSig.refusal (supplied := caller tx i coin) pure start change sbound
      prepared back).installed (empty := empty)
    obtain ⟨result, done⟩ := atLock.refuse small fits (by simp) (by simp) keyed kbound at' store
      early keyed view refused
    exact ⟨result, back, done⟩
  | ok ok =>
    obtain ⟨x, y, frame, decided⟩ := id back
    have reply := (AtCheckSig.reply (supplied := caller tx i coin) pure start change sbound
      prepared frame decided).installed (empty := empty)
    rw [size] at at'
    obtain ⟨result, done⟩ := atLock.answer small fits (by simp) (by simp) keyed kbound at'
      (by decide) store early keyed opcode view plain.2 plain.1 combo reply
    exact ⟨result, back, done⟩

/-- Some reply sequence exists, so the verifier does return. -/
theorem KeyRun.witness
    (run : KeyRun encode compact flags tx i coin signed sig pk signature key empty p q buffer
      t z u v answer) :
    ∃ w result, Returned flags signature key p q empty u v answer w result := by
  have answers := run.answers
  have every := run.every
  cases answer with
  | error e =>
    obtain ⟨w, bad⟩ := answers
    exact ⟨w, every w bad⟩
  | ok ok =>
    obtain ⟨x, _, _, frame, decides⟩ := answers
    obtain ⟨y, w, done⟩ := decides.witness
    exact ⟨w, every w ⟨x, y, frame, done⟩⟩

/-- The verdict that the answer and the witness rule give. -/
def accepts (flags : Flags) (empty : Bool) (answer : Except Script.ScriptError Bool) : Bool :=
  Spend.passes answer && (!flags.witness || empty)

/-- The status word for this answer: success, EVAL_FALSE, SIG_DER or
WITNESS_UNEXPECTED. -/
def answerStatus (flags : Flags) (empty : Bool) (answer : Except Script.ScriptError Bool) :
    BitVec 32 :=
  match answer with
  | .error _ => 23
  | .ok false => 2
  | .ok true => if flags.witness && !empty then 42 else 0

/-- The caller reads the verdict and the status and finds its registers. -/
theorem Returned.readback (h : Returned flags signature key p q empty u v answer w result) :
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = (if accepts flags empty answer then 1 else 0) ∧
      (readLE result.mem 0x4000 4).truncate 32 = answerStatus flags empty answer := by
  unfold Returned at h
  rcases answer with error | ok
  · obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, pc, regs, verdict, status, _⟩⟩ := h
    exact ⟨pc, regs, by simpa [accepts, Spend.passes] using verdict, by
      simpa [answerStatus] using status⟩
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, pc, regs, verdict, status, _⟩⟩ := h
  refine ⟨pc, regs, verdict.trans ?_, status.trans ?_⟩
  · cases ok <;> cases empty <;> cases on : flags.witness <;> simp [accepts, Spend.passes, on]
  cases ok <;> cases empty <;> cases on : flags.witness <;>
    simp [answerStatus, finalCode, on]

/-- Bitcoin Core on RV64 agrees with the Script rule for every P2PK spend
with one nonempty push and a key of 1 to 520 bytes. The verdict register is
one exactly if `scriptCheck` accepts. -/
theorem agree_pubKey (flags : Flags) (limits : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true) (rep : Faithful encode compact) :
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let empty := (tx.inputWitness i).isEmpty
    let answer := checkSigAnswer flags (inputSpend coins i tx) .base pk signature.data key.data
    ∃ signed p q buffer t z u v,
      signed.code.val = Script.ecdsaScriptCode .base pk signature.data ∧
      KeyRun encode compact flags tx i coin signed sig pk signature key empty p q buffer t z u v
        answer ∧
      (∃ w result, Returned flags signature key p q empty u v answer w result) ∧
      ∀ w result, Returned flags signature key p q empty u v answer w result →
        result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
        result.regs 10 = (if Script.scriptCheck flags coins i tx then 1 else 0) ∧
        (readLE result.mem 0x4000 4).truncate 32 = answerStatus flags empty answer := by
  intro sig pk empty answer
  obtain ⟨signed, p, q, buffer, t, z, u, v, code, run⟩ :=
    keyRun (coin := coin) flags limits selected seq lock keyed combo rep
      (coins.map Coin.output) empty
  refine ⟨signed, p, q, buffer, t, z, u, v, code, run, run.witness, fun w result back => ?_⟩
  have rule : Script.scriptCheck flags coins i tx = accepts flags empty answer :=
    Spend.scriptCheck_pubKey flags ordered selected spent seq.dataPushes lock
  rw [rule]
  exact back.readback

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
