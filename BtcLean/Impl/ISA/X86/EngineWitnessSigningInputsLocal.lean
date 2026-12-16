import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsData

/-!
  # The x86-64 serializer stack and input cursor

  Checked claims:
  * A local stack update preserves the effective signing record and upper caller slots.
  * The two input saves fit their common stack interval.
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

variable {sp : Word}

/-- A local stack update leaves the upper encoder words and transaction
intact. The limit is the first byte above that update. -/
theorem WireFrame.stack (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ serializerSP.toNat) :
    WireFrame m heap (sp.toNat + n) := by
  refine ⟨fun _ _ stack _ => frame _ _ (wireStackField stack lo hi), ?_⟩
  intro a k start finish
  exact frame _ _ (separate (by omega) (finish.trans hashPtr.isLt.le) (.inl start))

/-- The stable serializer fields survive each local store below the saved
BP that also leaves the one-byte marker flag intact. -/
theorem WireBody.stack (ctx : WireBody tx i hash sig method ptr q m)
    (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ (bodySP + 112).toNat)
    (flag : DisjointRead sp n (bodySP + 79) 1) :
    WireBody tx i hash sig method ptr q heap :=
  ctx.after (WireFrame.stack frame lo (hi.trans (by decide))) hi (frame _ _ flag)

/-- The measured count and pointer saves use two distinct words between
the spilled loop index and the original saved BP. -/
theorem inputsHeader_frame (m : Memory) (tx : Word) :
    Framed m (inputsHeader m bodySP tx) (bodySP + 88) 24 := by
  intro a k gap
  have high : DisjointRead (bodySP + 104) 8 a k := gap.storeField 16 8 (by decide)
  have low : DisjointRead (bodySP + 88) 8 a k := gap.storeField 0 8 (by decide)
  rw [inputsHeader, low.read_store, high.read_store]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
