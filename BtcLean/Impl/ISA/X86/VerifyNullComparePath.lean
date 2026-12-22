import BtcLean.Impl.ISA.X86.VerifyNullCompareFrame

/-!
  # The null-signature execution through the comparison reply

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The linked compare test and releases put the precise key-hash equality in R13B.
  * A continuation retains every comparison response and scratch choice.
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
def NullThroughCompare [supplied : Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (m : Memory) (sig hash key : List UInt8)
    (next : State → State → State → Prop) : Prop :=
  let array := Core.SequencePool.headers 4
  let fresh := Core.SequencePool.payload 2
  NullThroughHash flags m sig hash key fun s call result ended =>
    ∃ checked target invoked,
      NullLiteralPath flags hash key s ended checked ∧
      NullCommitment hash key array fresh call result checked ∧
      NullFromLiteral hash key checked target ∧
      AtNullCompare hash key array fresh call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      NullOriginal flags key s target.mem ∧
      ∀ ret, CompareReply invoked ret → ∀ scratch volatile,
        let back := compareReturn invoked ret scratch volatile
        CompareBack array ret target back ∧ ∃ out u,
          NullCompared hash key array fresh target back out ∧
          NullOperands hash key array fresh target out u ∧
          NullOriginal flags key s u.mem ∧ next s target u

/-- The checked comparison and two releases leave the answer in
R13B, with the actual OP_CHECKSIG still pending on either branch. -/
theorem compareNullCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data fun _ _ u =>
        u.pc = coreAMD64EvalScriptBase + 17868 ∧
        (u.regs 13).truncate 8 = (if Hash160.hash160 right.data = hash then 1 else 0) ∧
        ScriptRange u.mem (data + 24) (data + 25) [172] := by
  intro supplied
  apply (pushNullCommitment m empty flags seq pk size).extend
  intro s t u v back call done ripemd fourth fin result ended _ _ _ _ _ published
  rintro ⟨checked, path, pushed⟩
  obtain ⟨target, invoked, route, site, library, original⟩ := path.compare pushed size
  refine ⟨checked, target, invoked, path, pushed, route, site, library, original,
    fun ret reply scratch volatile => ?_⟩
  have returned := site.returned ret scratch volatile
  obtain ⟨out, tested⟩ := site.test reply returned
  obtain ⟨last, released⟩ := tested.released site.prior size rfl published.earlier
  exact ⟨returned, out, last, tested, released, original.after (comparisonNullKeeps tested
    released),
    released.pc, released.equal, released.rest⟩

/-- Appending a continuation preserves the original caller and
all hash and comparison choices in the same order. -/
theorem NullThroughCompare.extend [supplied : Core.CallerMemory (BitVec 64)]
    {P Q : State → State → State → Prop}
    (h : NullThroughCompare flags m sig hash key P)
    (step : ∀ {s call result target invoked out u},
      AtNullCompare hash key (Core.SequencePool.headers 4)
        (Core.SequencePool.payload 2) call result target invoked →
      NullOperands hash key (Core.SequencePool.headers 4)
        (Core.SequencePool.payload 2) target out u →
      NullOriginal flags key s u.mem →
      P s target u → Q s target u) :
    NullThroughCompare flags m sig hash key Q := by
  apply NullThroughHash.extend h
  intro s t u v back call done ripemd fourth fin result ended _ _ _ _ _ _
  rintro ⟨checked, target, invoked, path, pushed, route, selected, library, original, choices⟩
  refine ⟨checked, target, invoked, path, pushed, route, selected, library, original,
    fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, last, tested, released, kept, more⟩ := choices ret reply scratch volatile
  exact ⟨abi, out, last, tested, released, kept, step selected released kept more⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
