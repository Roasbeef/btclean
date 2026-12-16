import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagGrant

/-!
  # The RV64 signing method memory frame

  Checked claims:
  * The writer and its recorded caller remain intact through allocation.
  * The four-byte scratch extent is separate from the channel and all previous fields.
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

/-- The four allocated method bytes lie above the original protected memory. -/
theorem tagKept (step : Framed m heap tagPtr 4) :
    Core.Heap.Preserved live old 296 m heap := by
  have kept : Core.Heap.Preserved live old 296 m heap := by
    intro x k access _
    apply step
    intro j hj
    have low := (access.2 j hj).1
    have high : 0x4000000 ≤ tagPtr.toNat := by decide
    have top : tagPtr.toNat + 4 ≤ 2 ^ 64 := by decide
    rw [BitVec.toNat_sub]
    omega
  exact kept

/-- A write within the fresh method buffer leaves all live writer
fields, text and SHA receiver bytes unchanged. -/
theorem WireWriter.tagged (ready : WireWriter m prior)
    (step : Framed m heap tagPtr 4) : WireWriter heap prior := by
  have kept := tagKept step
  refine ⟨SigningSerial.after ready.linked kept, ready.methods.after kept, ready.pool.after kept,
    ?_, ?_, ready.fresh, ready.stream.after step ?_⟩
  · rw [step _ _ (separate (by decide) (by decide) (by decide)), ready.guard]
  · rw [step _ _ (separate (by decide) (by decide) (by decide)), ready.table]
  exact separate (by decide) (by decide) (by decide)

/-- The resumed writer and all methods are live after arbitrary
private stack use and the four fresh bytes. -/
theorem TagGrant.writer (grant : TagGrant scratch a b) (ready : WireWriter a.mem prior) :
    WireWriter b.mem prior := by
  rw [grant.mem]
  have saved := ready.stack (streamPrivate_frame tagSP scratch a.mem) (by decide) (by decide)
  exact saved.tagged (LegacyBuffer.clear_frame _ _ _)

/-- The method allocation protects the original verifier memory,
including the low guard and all linked code. -/
theorem TagGrant.kept (grant : TagGrant scratch a b) :
    Core.Heap.Preserved live old 296 a.mem b.mem := by
  rw [grant.mem]
  have stack := streamPrivate_frame tagSP scratch a.mem
  have keep : Core.Heap.Preserved live old 296 a.mem (streamPrivate tagSP scratch a.mem) :=
    fun _ _ seen safe => stack _ _ (outside (by decide) (by decide) seen safe)
  exact keep.trans (tagKept (LegacyBuffer.clear_frame _ _ _))

/-- Every read between the two changed regions is preserved. -/
theorem TagGrant.read (grant : TagGrant scratch a b) {p : Word} {k : Nat}
    (lo : tagSP.toNat ≤ p.toNat) (hi : p.toNat + k ≤ tagPtr.toNat) :
    readLE b.mem p k = readLE a.mem p k :=
  grant.caller.2.2.2.read (bufferCaller (by decide) lo hi)

/-- Both active links and all interface arguments survive the service. -/
theorem TagGrant.slots (grant : TagGrant scratch a b) (slots : TagSlots method a.mem) :
    TagSlots method b.mem := by
  unfold TagSlots
  simp (disch := decide) only [grant.read]
  exact slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
