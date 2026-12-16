import BtcLean.Impl.ISA.X86.EngineWitnessSigningBytes

/-!
  # The working header and saved signing method

  Checked claims:
  * The reached working transaction has the independent legacy
    input and output serialization. Its encoded bytes and method give
    the preimage and digest on every ordinary signing path.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Script.Sighash BtcLean.Serialize

variable {tx : Tx} {hash sig : List UInt8} {w : State}

/-- Read the entire modified body, its serialized preimage and the
independent signing digest from the working transaction and method slot. -/
def SigningPreimage (tx : Tx) (i : Nat) (hash sig : List UInt8)
    (method : UInt8) (m : Memory) : Prop :=
  let actual := TxRead.body m (signingSP + 72)
  let tag := UInt32.ofBitVec ((readLE m (signingSP + 280) 4).truncate 32)
  let bytes := Codec.encode actual ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode hash sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode hash sig) tx i method.toUInt32

/-- The full edited header and script bytes determine the preimage.
This equality applies the Lean codec at the reached memory. -/
theorem SigningReady.preimage
    (copied : CloneCopied tx.body i method ptr (keyHashCode hash sig) a b z)
    (original : TxFixture.BodyAt z.mem (window 0 + 8) i tx.body)
    (ready : SigningReady tx.body i method ptr (keyHashCode hash sig).length z w)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SigningPreimage tx i hash sig method w.mem := by
  obtain ⟨_, _, _, _, _, _, kind, _, _⟩ := ready.frame.slots copied.slots
  have actual : (readLE w.mem (signingSP + 280) 4).truncate 32 = method.toUInt32.toBitVec :=
    kind
  have fields := TxCopy.body_signing (code := LegacyInputs.keyHashScript hash sig size)
    ready.fields.version ready.fields.lock original.valid regular
    ready.data.inputs ready.data.outputs ready.fields.inputSlice
    (ready.fields.outputSlice regular) (fun k hk =>
      (ready.frame.byte copied.address.1 copied.address.2 k hk).trans (copied.program k hk))
    (ready.frame.outputBytes original)
  exact ⟨congrArg UInt32.ofBitVec actual,
    TxCopy.body_preimage size original.valid regular actual fields,
    TxCopy.body_digest (tx := tx) size original.valid regular actual fields⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
