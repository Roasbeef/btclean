import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireMessage
import BtcLean.Impl.ISA.X86.ExecuteWireSecond
import BtcLean.Impl.ISA.ShaStreamSum

/-!
  # Saved x86-64 driver resources across both SHA calls

  Checked claims:
  * The original driver code, SHA routine and higher stack fields survive the service writes.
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

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- The two hash calls still have the original return address,
saved BP, result buffer, entry bytes and goroutine guard. -/
structure DriverHeld (m : Memory) : Prop where
  /-- The double-hash driver remains mounted. -/
  code : Loaded live old m btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw
    (UserSpan permissions.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
  /-- The one-shot SHA method is the original key-hash routine. -/
  sha256 : Loaded live old m btcdAMD64Sha256Base btcdAMD64Sha256
    (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size)
  /-- The TLS guard remains available. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The driver's caller retained its BP. -/
  base : readLE m (driverSP + 104) 8 = signingSP + 240
  /-- The original signing function resumes at +668. -/
  link : readLE m signingSP 8 = btcdAMD64CalcSignatureHashBase + 668
  /-- The signing routine's result pointer is unchanged. -/
  result : readLE m (signingSP + 232) 8 = singlePtr

/-- Earlier checked returns already supply all the needed driver resources. -/
theorem MessageReady.held (state : MessageReady origin prior v) : DriverHeld v.mem :=
  ⟨SigningSerial.driver state.data.ready.linked, state.data.code.sha256, state.data.ready.guard,
    state.upper.2.2.2.2.2.1, state.upper.2.2.2.2.2.2.1, state.upper.2.2.2.2.2.2.2⟩

/-- Both calls may use the private stack, the low 64 bytes of the
driver frame and the separately allocated first digest. -/
theorem DriverHeld.after (state : DriverHeld m)
    (kept : Core.Heap.Preserved live old 296 m heap)
    (guard : readLE heap (0x6000 + 16) 8 = readLE m (0x6000 + 16) 8)
    (words : ∀ a : Word, (driverSP + 104).toNat ≤ a.toNat →
      a.toNat + 8 ≤ (signingSP + 240).toNat → readLE heap a 8 = readLE m a 8) :
    DriverHeld heap := by
  refine ⟨state.code.after kept, state.sha256.after kept, ?_,
    (words _ le_rfl (by decide)).trans state.base,
    (words _ (by decide) (by decide)).trans state.link,
    (words _ (by decide) (by decide)).trans state.result⟩
  exact guard.trans state.guard

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
