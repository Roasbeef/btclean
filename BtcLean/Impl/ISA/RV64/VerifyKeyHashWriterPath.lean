import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterContinuation
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedReach

/-!
  # From the selected RV64 checker call to the input count

  The regular legacy branch starts with the version of the transaction
  that supplied the checker. The write service can change volatile
  registers and private stack bytes.

  Checked claims:
  * Execution reaches the writer with the first four signing bytes.
  * All admitted replies keep the same saved caller and signing prefix.
  * At least one such reply exists.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {hash signature key : List UInt8}
  {method : UInt8} {ptr address array : Word}

open BtcLean.Serialize

/-- The version has entered the stream and the count test still has
the input stride inverse and ANYONECANPAY mask. -/
def AtCount (body : TxBody) (i : Nat) (method : UInt8) (entry out : State) : Prop :=
  out.pc = coreRV64SignatureHashBase + 254 ∧ out.regs 19 = mask method ∧
    out.regs 18 = 0x4ec4ec4ec4ec4ec5 ∧ Live entry i method (Codec.encode body.version) out

/-- The checked legacy branch reaches the version write. Its measured
argument is the signing prefix, and every response resumes at the count test. -/
def VersionPath (tx : Tx) (i : Nat) (hash signature : List UInt8)
    (method : UInt8) (entry : State) (next : State → Prop) : Prop :=
  ∃ a b, AtHashChoice tx.body i method entry a ∧ AtVersion method a b ∧
    Request [] (Codec.encode tx.body.version) (coreRV64SignatureHashBase + 254) b ∧
    ShaReply.argument b.mem (b.regs 11) (b.regs 12) =
      (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) tx.body i
        method.toUInt32).take 4 ∧
    (∃ out, Reply b out) ∧ ∀ out, Reply b out → AtCount tx.body i method entry out ∧ next out

/-- Each selected hash call taking the ordinary branch submits the
version and reaches the count test for every permitted reply. -/
theorem submitVersion
    (h : AtSignatureHash (supplied := caller tx i coin) hash signature key ptr address array
      r q method s t) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    VersionPath tx i hash signature method t (fun _ => True) := by
  let supplied := caller tx i coin
  have origin := h.selected limits selected size
  obtain ⟨a, c⟩ := h.choose limits selected size
  have site := c.pc
  rw [hashDestination, ite_eq_right regular] at site
  have image := h.memory.inputs.image
  have current := image.trace c.path
  have guard : readLE a.mem 0x6028 8 = 0xc0ffee :=
    (c.frame _ _ (away (by decide))).trans h.memory.inputs.guard
  have top := c.regs.1
  obtain ⟨b, live⟩ := startVersion current size site top c.regs.2.2.2.2.1
    (c.modes origin.mode).2 guard
  have request := live.request current size limits selected top signature
  exact ⟨a, b, c, live, request, live.argument current size limits selected _, reply_exists b,
    fun _ ok => ⟨afterVersion c origin.mode live request ok, trivial⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
