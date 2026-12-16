import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCapture
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningSerializer

/-!
  # The body and method captured by the RV64 signing caller

  Checked claims:
  * Reading both fields through the closure argument reconstructs
    the transaction preimage and original legacy hash via the Lean codec.
  * The argument names the caller's installed executable callback.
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

open BtcLean.Script.Sighash BtcLean.Serialize

variable {tx : Tx} {h sig : List UInt8} {x : State}

/-- The closure supplies the entire body address and the encoded
method word whose concatenation determines the legacy hash. -/
def SigningMessage (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (m : Memory) (closure : Word) : Prop :=
  let actual := TxRead.body m (readLE m (closure + 8) 8)
  let tag := UInt32.ofBitVec ((readLE m (closure + 16) 4).truncate 32)
  let bytes := Codec.encode actual ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode h sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode h sig) tx i method.toUInt32

/-- The preimage and hash use both actual captured values at the driver entry. -/
theorem SigningCapture.message (capture : SigningCapture method x)
    (pre : SigningPreimage tx i h sig method x.mem) :
    SigningMessage tx i h sig method x.mem (x.regs 10) := by
  unfold SigningMessage
  dsimp only
  rw [capture.2.1, capture.2.2.1]
  have selected := pre.1
  unfold SigningPreimage at pre
  dsimp only at pre
  rw [selected] at pre
  exact pre

/-- The pointer read from the argument names the installed executable callback. -/
theorem SigningCapture.callback (capture : SigningCapture method x)
    (linked : SigningSerial x.mem) :
    Loaded live old x.mem (readLE x.mem (x.regs 10) 8) btcdRV64CalcSignatureHashFunc
      (TextAccess permissions (readLE x.mem (x.regs 10) 8) btcdRV64CalcSignatureHashFunc.size) := by
  rw [capture.1]
  exact SigningSerial.callback linked

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
