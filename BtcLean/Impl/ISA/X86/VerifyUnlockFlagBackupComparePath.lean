import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCompare

/-!
  # Flagged P2PKH through the actual comparison and operand releases

  The reply and volatile registers are chosen after the resolved
  comparison entry. The same execution tests the result and retires
  the literal and digest, retaining the original key and signature.

  Checked claims:
  * Both P2SH branches reach the comparison with exact 20-byte operands.
  * Every admissible reply gives the correct Boolean byte at +17868.
  * All original inputs, both caller frames and the saved pair survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {m : Memory}
  {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- The actual four hash responses precede the commitment push,
comparison call, result test and releases of the two operands. -/
def ThroughCompare [supplied : Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (m : Memory) (sig hash signature key : List UInt8)
    (next : Word → Word → State → State → State → Prop) : Prop :=
  let array := Core.SequencePool.headers 4
  let fresh := Core.SequencePool.payload 2
  ThroughHash flags m sig hash signature key fun ptr address s call result ended =>
    ∃ checked target invoked,
      LiteralPath flags hash signature key ptr address s ended checked ∧
      PushedCommitment hash signature key ptr address array fresh call result checked ∧
      FromLiteral hash signature key ptr address checked target ∧
      AtCompare hash signature key ptr address array fresh call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      Original flags signature key s target.mem ∧
      ∀ ret, CompareReply invoked ret → ∀ scratch volatile,
        let back := compareReturn invoked ret scratch volatile
        CompareBack array ret target back ∧ ∃ out u,
          Compared hash signature key ptr address array fresh target back out ∧
          ReleasedOperands hash signature key ptr address array fresh target out u ∧
          Original flags signature key s u.mem ∧ next ptr address s target u

/-- The checked comparison and two releases leave the answer in
R13B, with the actual OP_CHECKSIG still pending on either branch. -/
theorem compareCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun _ _ _ _ u =>
        u.pc = coreAMD64EvalScriptBase + 17868 ∧
        (u.regs 13).truncate 8 = (if Hash160.hash160 right.data = hash then 1 else 0) ∧
        ScriptRange u.mem (data + 24) (data + 25) [172] := by
  intro supplied
  apply (pushCommitment m empty flags seq pk size).extend
  intro ptr address s t u v back call done ripemd fourth fin result ended _ _ _ _ _ published
  rintro ⟨checked, path, pushed⟩
  obtain ⟨target, invoked, route, site, library, original⟩ := path.compare pushed size
  refine ⟨checked, target, invoked, path, pushed, route, site, library, original,
    fun ret reply scratch volatile => ?_⟩
  have returned := site.returned ret scratch volatile
  obtain ⟨out, tested⟩ := site.test reply returned
  obtain ⟨last, released⟩ := tested.released site.prior size rfl published.earlier
  exact ⟨returned, out, last, tested, released, original.after (comparisonKeeps tested released),
    released.pc, released.equal, released.rest⟩

/-- Appending a continuation preserves the original caller and
all hash and comparison choices in the same order. -/
theorem ThroughCompare.extend [supplied : Core.CallerMemory (BitVec 64)]
    {P Q : Word → Word → State → State → State → Prop}
    (h : ThroughCompare flags m sig hash signature key P)
    (step : ∀ {ptr address s call result target invoked out u},
      AtCompare hash signature key ptr address (Core.SequencePool.headers 4)
        (Core.SequencePool.payload 2) call result target invoked →
      ReleasedOperands hash signature key ptr address (Core.SequencePool.headers 4)
        (Core.SequencePool.payload 2) target out u →
      Original flags signature key s u.mem →
      P ptr address s target u → Q ptr address s target u) :
    ThroughCompare flags m sig hash signature key Q := by
  apply ThroughHash.extend h
  intro ptr address s t u v back call done ripemd fourth fin result ended _ _ _ _ _ _
  rintro ⟨checked, target, invoked, path, pushed, route, selected, library, original, choices⟩
  refine ⟨checked, target, invoked, path, pushed, route, selected, library, original,
    fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, last, tested, released, kept, more⟩ := choices ret reply scratch volatile
  exact ⟨abi, out, last, tested, released, kept, step selected released kept more⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
