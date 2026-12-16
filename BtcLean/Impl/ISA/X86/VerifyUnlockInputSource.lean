import BtcLean.Impl.ISA.X86.VerifyUnlockInputFrame

/-!
  # The ordinary loop's transaction and executable images

  The larger nested scratch belongs to CompactSize. Even its full
  extent is disjoint from the supplied transaction, the script object
  and the caller's guard.

  Checked claims:
  * A write confined to the loop's caller frame preserves the executable
    images, the supplied transaction and every byte of the script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Impl.ISA.TokenizerImages

/-- Persistent read-only inputs to the serializer of the chosen transaction. -/
structure InputSource (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (m : Memory) : Prop where
  /-- The transaction is inside the proven layout bounds. -/
  limits : Spend.TxLimits body
  /-- The selected index belongs to this vector. -/
  valid : i < body.inputs.val.length
  /-- The P2PKH commitment has its fixed length. -/
  size : hash.length = 20
  /-- The entire supplied transaction and checker survive. -/
  caller : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image body i coin) m
  /-- The linked signing routine remains mapped and executable. -/
  text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash m ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size
  /-- Both the count helper and the underlying SHA writer remain available. -/
  writers : CompactImages m
  /-- The linked instruction reader is available to the selected script. -/
  reader : Mapped coreAMD64GetOpBase coreAMD64GetOp m ∧
    UserSpan permissions.executable coreAMD64GetOpBase coreAMD64GetOp.size
  /-- The on-stack script still uses its original inline allocation. -/
  storage : Core.Storage m scriptCode scriptCode (Spend.keyHashCode hash signature).length
  /-- Every processed script byte remains available. -/
  script : Core.ScriptRange m scriptCode
    (scriptCode + word (Spend.keyHashCode hash signature).length)
    (Spend.keyHashCode hash signature)
  /-- The caller guard still agrees with the thread's guard. -/
  guard : readLE m (hashSP + 728) 8 = readLE m 0x6028 8

variable {body : TxBody}

/-- The loop memory still contains the exact checker fields and every
record of the supplied transaction. -/
theorem InputSource.fields (h : InputSource body i coin hash signature m) :
    Core.CheckerFields m checker transaction i coin.output.value.toBitVec ∧ BodyAt m body :=
  Core.Legacy.fields h.limits (List.getElem?_eq_getElem h.valid) h.caller

/-- Altering only the extended 4896-byte local frame preserves every
read-only source used by the transaction serializer. -/
theorem InputSource.after (h : InputSource body i coin hash signature m)
    (frame : Scan.Framed m heap (scratchAt compactLink) 4896) :
    InputSource body i coin hash signature heap := by
  have wr : UserSpan permissions.writable (scratchAt compactLink) 4896 :=
    writable (by decide) (by decide)
  have code : DisjointRead (scratchAt compactLink) 4896 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨h.limits, h.valid, h.size,
    fun a inside => (keepsInput frame a inside).trans (h.caller a inside),
    ⟨frame.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame,
    ⟨frame.mapped (Eval.Payload.textAway wr h.reader.2) h.reader.1, h.reader.2⟩,
    ?_, ?_, ?_⟩
  · unfold Core.Storage
    rw [frame (scriptCode + 28) 4 (code.field 28 4 (by decide)),
      frame scriptCode 8 (separate (by decide) (by decide) (by decide))]
    exact h.storage
  · apply h.script.after
    intro j hj
    rw [Spend.keyHashCode_length h.size] at hj
    exact frame.byte code (by split at hj <;> omega)
  rw [frame _ 8 (separate (by decide) (by decide) (by decide)), h.guard,
    frame _ 8 (separate (by decide) (by decide) (by decide))]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
