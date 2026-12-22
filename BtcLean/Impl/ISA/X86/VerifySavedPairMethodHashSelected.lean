import BtcLean.Impl.ISA.X86.VerifySavedPairMethodHashFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyHash

/-!
  # The selected transaction at the flagged SignatureHash entry

  The witness header occupies a separate region. Reading the checker
  through the two scripts therefore recovers the original input and
  amount. At the hash entry we can read the expected digest before
  the callee executes any instructions.

  Checked claims:
  * The actual arguments recover the selected transaction and input.
  * The shortened signature and active script specify the independent legacy digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t : State}

open Core.Legacy (checker transaction BodyAt image)
open Core.Legacy.Readback (body item signingHash signingBytes)
open Spend (keyHashCode)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}

/-- Installing the witness header preserves the checker and all the
transaction fields that the linked SignatureHash call can read. -/
theorem witnessKeepsLegacy (m : Memory) (empty : Bool) :
    Keeps Core.Legacy.region m (Core.SequenceWitness.install m empty) := by
  intro a inside
  have away : DisjointRead Core.SequenceWitness.address 24 a 1 := by
    unfold Core.Legacy.region at inside
    apply Core.SequenceWitness.apart
    omega
  have same := Core.SequenceWitness.frame m empty _ _ away
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- At SignatureHash the flagged route, checker and register arguments
all refer to the same selected input and original key. -/
structure SelectedHash (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (method : UInt8)
    (origin target u t : State) : Prop where
  /-- The hash call follows both encoding checks on the supplied caller. -/
  reached : let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    MethodHash flags hash signature key ptr address method origin target u t
  /-- The saved flag word and the outer caller still belong to this invocation. -/
  caller : CheckCaller flags signature key origin t.mem ∧
    readLE t.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags
  /-- Control reaches the pinned callee. -/
  pc : t.pc = coreAMD64SignatureHashBase
  /-- The entire target image is mapped and executable. -/
  text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash t.mem ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size
  /-- The transaction, index, amount and null cache match the selected input. -/
  selected : t.regs 2 = transaction ∧ t.regs 1 = word i ∧
    readLE t.mem (t.regs 9) 8 = coin.output.value.toBitVec ∧ readLE t.mem (t.regs 4 + 16) 8 = 0
  /-- The callee receives the active script and original final byte. -/
  args : t.regs 6 = scriptCode ∧ t.regs 8 = method.toBitVec.zeroExtend 64
  /-- Every represented transaction field survives with the checker. -/
  fields : Core.CheckerFields t.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt t.mem tx.body
  /-- The transaction pointer reads back the full original body. -/
  transactionBytes : body t.mem (t.regs 2) = tx.body
  /-- R13 points to the signature without its hash type. -/
  signatureBytes : item t.mem (t.regs 13) = signature.dropLast
  /-- The digest specified by the actual arguments is the independent legacy digest. -/
  digest : signingHash (signingBytes t.mem checker (t.regs 6) method.toUInt32) =
    Script.Sighash.legacy (keyHashCode hash signature) tx i method.toUInt32

/-- Reading the flagged hash request recovers the selected transaction,
input, spent amount, shortened signature and expected legacy digest. -/
theorem MethodHash.select
    (h : let _supplied : Core.CallerMemory (BitVec 64) :=
        ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
      MethodHash flags hash signature key ptr address method origin target u t)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) :
    SelectedHash flags tx i coin hash signature key ptr address method origin target u t := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨caller, saved, _, _⟩ := h.caller good
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.path
  have initial := witnessKeepsLegacy (image tx.body i coin) (tx.inputWitness i).isEmpty
  have prior := Core.Legacy.fields limits selected fun a ha =>
    (call.before.source.keepsLegacy size a ha).trans (initial a ha)
  have current := Core.Legacy.fields limits selected fun a ha =>
    (call.memory.source.keepsLegacy size a ha).trans (initial a ha)
  obtain ⟨_, base, idx, amount, cache⟩ :=
    call.call.fields prior.1 (Core.Legacy.indexFits limits selected)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  obtain ⟨storage, read⟩ := call.memory.legacyScript size
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  refine ⟨h, ⟨caller, saved⟩, call.call.pc, call.memory.source.signatureHash size,
    ⟨base, idx, amount, cache⟩, ⟨call.args.1, call.args.2.2.1⟩, current, ?_, ?_, ?_⟩
  · rw [base]
    exact Core.Legacy.Readback.readBody current.2 limits
  · rw [call.call.saved.2.2.2.2.1]
    apply Core.Legacy.Readback.readItem call.shorter
    rw [List.length_dropLast]
    omega
  rw [call.args.1]
  exact Core.Legacy.Readback.keyHashDigest current.1 current.2 limits valid size
    storage read method.toUInt32

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
