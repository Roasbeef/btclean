import BtcLean.Impl.ISA.Core.LegacyCaller
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyImage
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySource
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerPath

/-!
  # Reading the selected legacy transaction at the x86-64 hash call

  The caller supplies the selected transaction before either script
  runs. The checked call passes the very same transaction and input
  index. Functional readback gives the expected legacy digest at the
  callee's entry, before any hash instructions have executed.

  Checked claims:
  * The callee receives the original transaction, input index, amount,
    null cache, script and hash type.
  * The vector in R13 contains the signature without its method byte.
  * Reading the active script and caller fields gives the independent
    legacy digest, including missing-output SINGLE.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Core.Legacy (checker transaction BodyAt)
open Core.Legacy.Readback (body item signingBytes signingHash)
open Spend (keyHashCode)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

/-- The interpreter's active script is precisely the independent
legacy P2PKH script code, including removal of a matching push. -/
theorem CheckerData.legacyScript [supplied : Core.CallerMemory (BitVec 64)]
    (data : CheckerData hash signature key array ptr address m) (size : hash.length = 20) :
    Core.Storage m scriptCode scriptCode (keyHashCode hash signature).length ∧
    Core.ScriptRange m scriptCode (scriptCode + word (keyHashCode hash signature).length)
      (keyHashCode hash signature) := by
  rw [← Spend.findAndDelete_keyHashCode size]
  exact ⟨data.storage, data.script⟩

/-- At SignatureHash entry the caller fields, argument registers and
represented stack all describe the same input and processed script. -/
structure LegacyHashEntry (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (ptr address array : Word) (method : UInt8) (v u t : State) : Prop where
  /-- The entire checker call starts with this transaction already supplied. -/
  reached : letI := Core.Legacy.caller tx i coin
            SignatureHashPath hash signature key ptr address array method v u t
  /-- Control reaches the pinned entry address. -/
  pc : t.pc = coreAMD64SignatureHashBase
  /-- The full target image is present and executable. -/
  text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash t.mem ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size
  /-- The transaction, input and amount match the selected caller arguments. -/
  selected : t.regs 2 = transaction ∧ t.regs 1 = word i ∧
    readLE t.mem (t.regs 9) 8 = coin.output.value.toBitVec ∧ readLE t.mem (t.regs 4 + 16) 8 = 0
  /-- The callee arguments name the active script and original final byte. -/
  args : t.regs 6 = scriptCode ∧ t.regs 8 = method.toBitVec.zeroExtend 64
  /-- The checker and every represented transaction field survive. -/
  fields : Core.CheckerFields t.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt t.mem tx.body
  /-- The transaction pointer reads back the full original body. -/
  transactionBytes : body t.mem (t.regs 2) = tx.body
  /-- R13 names the exact signature prefix without the hash type. -/
  signatureBytes : item t.mem (t.regs 13) = signature.dropLast
  /-- The functional digest of the actual checker and script equals the legacy hash. -/
  digest : signingHash (signingBytes t.mem checker (t.regs 6) method.toUInt32) =
    Script.Sighash.legacy (keyHashCode hash signature) tx i method.toUInt32

/-- The linked argument loads and the surviving transaction bytes give
the same selected input, spent amount, script code and expected hash. -/
theorem SignatureHashPath.legacy
    (h : letI := Core.Legacy.caller tx i coin
         SignatureHashPath hash signature key ptr address array method v u t)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    LegacyHashEntry tx i coin hash signature key ptr address array method v u t := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.path
  have prior := Core.Legacy.fields limits selected (call.before.source.keepsLegacy size)
  have current := Core.Legacy.fields limits selected (call.memory.source.keepsLegacy size)
  obtain ⟨_, base, idx, amount, cache⟩ :=
    call.call.fields prior.1 (Core.Legacy.indexFits limits selected)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  obtain ⟨storage, read⟩ := call.memory.legacyScript size
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  refine ⟨h, call.call.pc, call.memory.source.signatureHash size,
    ⟨base, idx, amount, cache⟩, ⟨call.args.1, call.args.2.2.1⟩,
    current, ?_, ?_, ?_⟩
  · rw [base]
    exact Core.Legacy.Readback.readBody current.2 limits
  · rw [call.call.saved.2.2.2.2.1]
    apply Core.Legacy.Readback.readItem call.shorter
    rw [List.length_dropLast]
    omega
  rw [call.args.1]
  exact Core.Legacy.Readback.keyHashDigest current.1 current.2 limits valid size
    storage read method.toUInt32

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
