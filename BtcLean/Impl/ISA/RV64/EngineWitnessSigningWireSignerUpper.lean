import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierDigest

/-!
  # The RV64 verifier survives ordinary signing

  Checked claims:
  * The previous link and protected caller reads agree from entry to the driver.
  * The verifier's 32-byte slice comes from that driver's actual result.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The transaction copies, header edits and result grant leave the saved
verifier unchanged outside the signing function's own argument area. -/
theorem SigningWriter.upper (writer : SigningWriter tx i h sig method w b x)
    (cut : SigningCut u v 116) (exit : StripReturned ptr code v t)
    (entry : CloneAt tx.body i method ptr code t c)
    (copy : CloneCopied tx.body i method ptr code c y z)
    (ready : SigningReady tx.body i method ptr code.length z w) : SigningUpper u.mem x.mem := by
  intro addr n lo hi gap
  have top := hi.trans (by decide : singlePtr.toNat ≤ 0x4070000)
  have bound := top.trans (by decide : 0x4070000 ≤ 2 ^ 64)
  have apart : ∀ {base : Word} {k : Nat}, base.toNat + k ≤ removalSP.toNat →
      DisjointRead base k addr n :=
    fun room => separate (room.trans (by decide)) bound (.inl (room.trans lo))
  rw [writer.held.read (.inr ⟨le_trans (by decide) lo, hi⟩),
    ready.frame.1 _ _ (readable top) (apart (by decide)),
    copy.kept.1 _ _ (readable top) (apart (by decide)),
    entry.call.frame _ _ (apart (by decide)), exit.frame.1 _ _ (apart (by decide))]
  exact cut.upper _ _ lo hi gap

/-- The preserved caller and protected memory at the actual driver
entry supply the original signer state at the +76 return. -/
theorem SignerReturned.verifier {prior : List UInt8} (ret : SignerReturned x.mem z c)
    (held : Core.Heap.Preserved live old 296 u.mem x.mem)
    (upper : SigningUpper u.mem x.mem)
    (data : ShaReply.argument c.mem (c.regs 10) (c.regs 11) = prior) :
    VerifierDigest u c prior :=
  ⟨ret.pc, ret.caller, ret.slice, data, held.trans ret.outer.kept,
    fun a n lo hi gap => (ret.outer.upper a n lo hi).trans (upper a n lo hi gap)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
