import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireGrant

/-!
  # The live RV64 slots across an outpoint writer response

  Checked claims:
  * The two return links lie immediately below or above the writer spills.
  * All remaining arguments and receiver bytes stay in the same execution.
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

/-- The caller slots, active input and received byte prefix in the outpoint helper. -/
structure PointLive (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (m : Memory) : Prop where
  /-- The measured row is current. -/
  held : InputHeld baseMem tx i h sig method ptr n m
  /-- The specified prefix is present in the digest receiver. -/
  ready : WireWriter m prior
  /-- The outpoint frame contains the same row and both interface words. -/
  point : WirePointSlots m (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The prior input frame still names the same row. -/
  input : WireInputSlots m (TxCopy.row (TxCopy.position i n method.toUInt32))

/-- The SHA reply appends exactly the transmitted bytes and retains
the saved links to the input writer and the original serializer body. -/
theorem PointLive.written (live : PointLive baseMem tx i h sig method ptr n prior s.mem)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = wirePointSP) (obj : s.regs 10 = hashPtr) :
    PointLive baseMem tx i h sig method ptr n (prior ++ payload) t.mem := by
  have above : WireAbove s.mem t.mem (wirePointSP.toNat + 40) :=
    reply.above top obj (by decide) (by decide)
  have saved := reply.savedLink top obj (by decide) (by decide)
  refine ⟨live.held.written reply top obj (by decide) (by decide),
    live.ready.afterWrite reply top obj (by decide) (by decide), ?_, ?_⟩
  · unfold WirePointSlots
    simp (disch := decide) only [show wirePointSP + 0 = wirePointSP from BitVec.add_zero _,
      saved, above.read]
    exact live.point
  unfold WireInputSlots
  simp (disch := decide) only [above.read]
  exact live.input

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
