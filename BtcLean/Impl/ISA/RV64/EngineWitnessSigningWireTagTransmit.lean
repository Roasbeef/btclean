import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagRoom

/-!
  # The final SHA response in the RV64 signing callback

  Checked claims:
  * Writer spill slots preserve both active links, the driver and the original result pointer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The method update returns to the binary writer. The active
header and two callers remain available around its four spill words. -/
theorem TagWriter.kept (writer : TagWriter baseMem method prior t)
    (reply : ShaWriteGrant scratch (btcdRV64BinaryWriteBase + 134) prior
      (Codec.encode method.toUInt32) t u) :
    WireWriter u.mem (prior ++ Codec.encode method.toUInt32) ∧ WriterSupport baseMem u.mem ∧
      readLE u.mem tagSP 8 = btcdRV64CalcSignatureHashFuncBase + 104 ∧
      readLE u.mem encoderSP 8 = btcdRV64DoubleHashRawBase + 176 := by
  have sp := writer.caller.1
  have obj := writer.receiver
  have upper : WireAbove t.mem u.mem (tagSP.toNat + 40) :=
    reply.above sp obj (by decide) (by decide)
  have link := reply.savedLink sp obj (by decide) (by decide)
  refine ⟨writer.held.ready.afterWrite reply sp obj (by decide) (by decide),
    writer.held.support.after (reply.driver sp obj (by decide) (by decide)).kept ?_,
      link.trans writer.held.slots.1,
    (upper (by decide) (by decide)).trans writer.held.slots.2.1⟩
  intro a k lo hi
  exact upper (le_trans (by decide) lo) hi

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
