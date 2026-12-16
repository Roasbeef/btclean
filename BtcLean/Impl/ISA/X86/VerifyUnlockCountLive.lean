import BtcLean.Impl.ISA.X86.VerifyUnlockCountFrame

/-!
  # Live caller fields at the input-loop continuation

  The SHA prefix has been extended by the full count. Every other
  live field here comes from the same checked caller as the earlier
  version write. Neither count width can replace the script object.

  Checked claims:
  * The reached return keeps the active checker, transaction, script,
    guard and the executable body of SignatureHash.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

variable {first second : Memory}

/-- Live values for the input loop immediately after the count return. -/
structure CountLive (body : TxBody) (i : Nat) (coin : Coin) (code : List UInt8)
    (out : State) : Prop where
  /-- SignatureHash continues at its call return site. -/
  pc : out.pc = coreAMD64SignatureHashBase + 2130
  /-- The reached caller's machine instructions remain available. -/
  text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash out.mem ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size
  /-- The checker still selects this input and amount on this transaction. -/
  checkerFields : Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec
  /-- The transaction memory still represents the original body. -/
  transactionFields : BodyAt out.mem body
  /-- The stack guard still agrees with the thread. -/
  guard : readLE out.mem (hashSP + 728) 8 = readLE out.mem (out.fsBase + 40) 8
  /-- The exact serialized script bytes are still available. -/
  script : Core.ScriptRange out.mem scriptCode (scriptCode + word code.length) code
  /-- The local count equals the original input vector length. -/
  count : (readLE out.mem (hashSP + 28) 4).truncate 32 = (word body.inputs.val.length).truncate 32
  /-- The reached receiver contains the independent Script prefix. -/
  prefixBytes : Core.Sha.Buffered out.mem writerContext (Core.Legacy.inputPrefix body 1)

/-- The selected transaction and processed script are still live in
the actual state returned by the input-count writer. -/
theorem CountWritten.live (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CountLive tx.body i coin (Spend.keyHashCode hash signature) out := by
  let _ := Core.Legacy.caller tx i coin
  have old := (prior.decision.memory size bound).source.keepsLegacy size
  obtain ⟨fields, body⟩ := Core.Legacy.fields limits selected (fun a inside =>
    (h.legacy a inside).trans ((prior.frame.legacy a inside).trans (old a inside)))
  obtain ⟨mapped, ex, _, _, _, _, _, fs, _⟩ := prior.continuation
  obtain ⟨pc, _, _, _, _, _, _, thread, _, bytes⟩ := h.result
  have text := h.frame.mapped (Eval.Payload.textAway (writable (by decide) (by decide)) ex) mapped
  refine ⟨pc, ⟨text, ex⟩, fields, body, ?_, ?_, h.count, bytes⟩
  · have guard := prior.saved.1
    rw [fs] at guard
    rw [thread, h.frame _ 8 (separate (by decide) (by decide) (by decide)), guard,
      h.frame _ 8 (separate (by decide) (by decide) (by decide))]
  have code : DisjointRead (scratchAt compactLink) 4896 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  apply (prior.operands size bound).2.1.after
  intro j hj
  rw [Spend.keyHashCode_length size] at hj
  exact h.frame.byte code (by split at hj <;> omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
