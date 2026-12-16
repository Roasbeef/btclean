import BtcLean.Impl.ISA.X86.EngineWitnessSigningCapture

/-!
  # The preimage at the callback's actual argument

  Checked claims:
  * The writer reads the modified transaction via the captured
    pointer and uses the four bytes beside it. Their independent
    serialization and digest agree with the selected spend.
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

/-- The closure fields provide both the transaction address and
the exact method word whose encodings define this preimage. -/
def SigningMessage (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (m : Memory) (closure : Word) : Prop :=
  let actual := TxRead.body m (readLE m (closure + 8) 8)
  let tag := UInt32.ofBitVec ((readLE m (closure + 16) 4).truncate 32)
  let bytes := Codec.encode actual ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode hash sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode hash sig) tx i method.toUInt32

/-- Reading through the argument of DoubleHashRaw recovers both
parts of the preimage and preserves the original digest calculation. -/
theorem SigningCapture.message (capture : SigningCapture method x)
    (pre : SigningPreimage tx i hash sig method x.mem) :
    SigningMessage tx i hash sig method x.mem (x.regs 0) := by
  obtain ⟨_, addr, kind, _⟩ := capture
  unfold SigningMessage
  dsimp only
  rw [addr, kind]
  have selected := pre.1
  unfold SigningPreimage at pre
  dsimp only at pre
  rw [selected] at pre
  exact pre

/-- The same completed write sequence preserves the guard read
and all eleven installed serializer images in the caller. -/
theorem SigningHeld.resources (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (ready : SigningReady body i method ptr code.length z w)
    (held : SigningHeld w.mem heap) (img : SigningSerial a.mem) :
    SigningSerial heap ∧ readLE heap (0x6000 + 16) 8 = 0x7000 := by
  have same := (start.kept copied.kept).trans (ready.frame.kept.trans held.kept)
  refine ⟨img.after same, ?_⟩
  exact (same _ _ (RV64.EngineWitness.low (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.guard

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
