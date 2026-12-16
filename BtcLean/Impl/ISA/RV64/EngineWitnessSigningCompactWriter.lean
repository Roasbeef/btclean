import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountAt
import BtcLean.Impl.ISA.RV64.ExecuteCompactPrepare

/-!
  # Live RV64 writer fields outside the serializer scratch

  Checked claims:
  * Permitted stack writes and scratch writes preserve the actual receiver.
  * Both transitions preserve read access to the loaded methods.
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

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- A bounded stack write below the serializer link preserves the writer,
all earlier bytes in the SHA receiver and its method pointer. -/
theorem WireWriter.stack (ready : WireWriter m prior) (step : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ serializerSP.toNat) : WireWriter heap prior := by
  have bound := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have kept : Core.Heap.Preserved live old 296 m heap := by
    intro a k access safe
    exact step a k (outside lo (hi.trans (by decide)) access safe)
  refine ⟨SigningSerial.after ready.linked kept, ready.methods.after kept, ready.pool.after kept,
    ?_, ?_, ready.fresh, ready.stream.after step ?_⟩
  · rw [step _ _ (separate (by omega) (by decide) (.inr (le_trans (by decide) lo))),
      ready.guard]
  · rw [step _ _ (separate (by omega) (by decide) (.inl (hi.trans (by decide)))),
      ready.table]
  exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

/-- A write confined to the eight-byte scratch slice leaves all
installed images, stack guard and digest fields intact. -/
theorem WireWriter.buffered (ready : WireWriter m prior)
    (step : Framed m heap buffer 8) : WireWriter heap prior := by
  have kept : Core.Heap.Preserved live old 296 m heap := by
    intro x k access safe
    apply step
    intro j hj
    have low := (access.2 j hj).1
    have high : 0x4000000 ≤ buffer.toNat := by decide
    have top : buffer.toNat + 8 ≤ 2 ^ 64 := by decide
    rw [BitVec.toNat_sub]
    omega
  refine ⟨SigningSerial.after ready.linked kept, ready.methods.after kept, ready.pool.after kept,
    ?_, ?_, ready.fresh, ready.stream.after step ?_⟩
  · rw [step _ _ (separate (by decide) (by decide) (by decide)), ready.guard]
  · rw [step _ _ (separate (by decide) (by decide) (by decide)), ready.table]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
