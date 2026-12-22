import BtcLean.Impl.ISA.X86.VerifySavedPairCheckCaller
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupVerifyWitness

/-!
  # The exact signature capacity test after a matching key hash

  Starting with the flagged VerifyScript caller, every admitted
  comparison reaches the builder branch selected by the original
  signature. The interpreter and optional P2SH backup are retained
  across all three possible header encodings.

  Checked claims:
  * The selected payload and its canonical header reach the capacity test.
  * Every match admits a comparison path to the selected branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- The matching comparison, handler, copy and insertions all belong
to one execution with the original caller and its live reader. -/
def HeaderRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word) (s target u x : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ before checked entry call t z out y,
    BooleanTest hash signature key array ptr address target u before ∧
    Matched flags signature key array ptr address s target before checked ∧
    SigInvocation flags hash signature key ptr address s checked entry call ∧
    SignatureHeader hash signature key array ptr address call t z out y ∧
    AtCapacity signature ptr y x ∧ CheckCaller flags signature key s x.mem

/-- Every admitted matching invocation reaches the capacity decision
with the real signature length, both vectors and the saved caller. -/
theorem reachHeader (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ x, HeaderRoute flags hash left.data right.data ptr address s target u x := by
  intro supplied
  apply (verifyCommitment m empty flags seq pk size).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨start, ⟨before, test, _, decided⟩, _⟩ := reached
  rw [ite_eq_left same] at decided
  obtain ⟨checked, entry, pass, actual⟩ := decided
  have bound := (seq.bounds left (by simp)).2
  obtain ⟨t, builder⟩ := actual.builder size
  obtain ⟨z, first⟩ := builder.insert size bound
  obtain ⟨back, marker⟩ := first.complete size bound
  obtain ⟨y, header⟩ := marker.complete size bound
  obtain ⟨x, cap⟩ := header.capacity bound
  exact ⟨x, before, checked, entry, start, t, z, back, y, test, pass, actual, header, cap,
    actual.locals.after (header.keeps cap)⟩

/-- A matching input admits a path from comparison to capacity check.
EAX contains the full push size. The 28-byte signature case grows.
`reachHeader` connects this path to the entry memory. -/
theorem existsHeader (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u x,
      HeaderRoute flags hash left.data right.data ptr address s target u x ∧
      x.pc = coreAMD64BuildSignatureScriptBase + (if left.data.length ≤ 27 then 133 else 480) ∧
      x.regs 0 = word (Script.pushEncoding left.data).length := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, x, reached⟩ :=
    (reachHeader m empty flags seq pk size same).witness
  refine ⟨ptr, address, s, target, u, x, reached, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ := reached
  exact ⟨cap.pc, cap.total⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
