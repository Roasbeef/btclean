import BtcLean.Impl.ISA.X86.VerifyUnlockInputSource
import BtcLean.Impl.ISA.X86.VerifyUnlockInputFlags

/-!
  # The ordinary loop starts with the actual selected caller

  The checker has already selected a transaction and processed its
  script code. The version and input count writes preserve those same
  values and the reader code loaded with them.

  Checked claims:
  * Every count continuation provides the original transaction, script,
    guard and executable images without a new caller hypothesis.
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

/-- The active transaction memory already contains the image of the
linked script reader used by the serializer. -/
theorem Source.inputReader [supplied : Core.CallerMemory (BitVec 64)] (h : Source hash m)
    (size : hash.length = 20) :
    Mapped coreAMD64GetOpBase coreAMD64GetOp m ∧
      UserSpan permissions.executable coreAMD64GetOpBase coreAMD64GetOp.size := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have ex : UserSpan permissions.executable coreAMD64GetOpBase coreAMD64GetOp.size :=
    executable (by decide) (by decide +kernel)
  exact ⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64GetOpBase) ok rfl)
    ex (held (by decide +kernel)) (by decide), ex⟩

/-- The selected version and count calls provide the serializer's input
source at the actual CompactSize return, including the script bytes. -/
theorem CountWritten.inputSource (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    InputSource tx.body i coin hash signature out.mem := by
  let _ := Core.Legacy.caller tx i coin
  have mem := prior.decision.memory size bound
  have delta : Scan.Framed d.mem s.mem (scratchAt compactLink) 4896 :=
    fun a k gap => prior.frame a k (gap.storeField 64 4832 (by decide))
  have wr : UserSpan permissions.writable (scratchAt compactLink) 4896 :=
    writable (by decide) (by decide)
  obtain ⟨mapped, ex⟩ := mem.source.inputReader size
  obtain ⟨code, text, _, _, _, _, _, fs, _⟩ := prior.continuation
  obtain ⟨storage, script, _⟩ := prior.operands size bound
  have guard := prior.saved.1
  rw [fs] at guard
  apply InputSource.after _ h.frame
  exact ⟨limits, (List.getElem?_eq_some_iff.mp selected).choose, size,
    fun a inside => (prior.frame.legacy a inside).trans (mem.source.keepsLegacy size a inside),
    ⟨code, text⟩, (mem.source.compactImages size).after delta,
    ⟨delta.mapped (Eval.Payload.textAway wr ex) mapped, ex⟩, storage, script, guard⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
