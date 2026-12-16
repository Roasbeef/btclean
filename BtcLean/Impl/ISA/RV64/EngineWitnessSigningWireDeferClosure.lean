import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferSaved
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferBack

/-!
  # The release closure and original RV64 caller

  Checked claims:
  * The disarmed closure retains the same eight-byte allocation.
  * The channel and actual digest survive writes inside the caller interval.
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

open BtcLean.Impl.ISA.SerializerChannel (channel)

/-- The encoder installed the executable release closure in the original image group. -/
theorem SigningSerial.release (images : SigningSerial m) :
    Loaded live old m btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer
      (TextAccess permissions btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size) :=
  images 5 rfl

/-- Writes in the stack interval preserve the linked methods, pool
handle, guard, interface and active SHA stream. -/
theorem WireWriter.caller (ready : WireWriter m prior) (step : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ old.toNat + 296) : WireWriter heap prior := by
  have bound := hi.trans (by decide : old.toNat + 296 ≤ 0x9000)
  have kept : Core.Heap.Preserved live old 296 m heap := fun a k access safe =>
    step a k (outside lo hi access safe)
  refine ⟨SigningSerial.after ready.linked kept, ready.methods.after kept, ready.pool.after kept,
    ?_, ?_, ready.fresh, ready.stream.after step ?_⟩
  · rw [step _ _ (separate (by omega) (by decide) (.inr (le_trans (by decide) lo))),
      ready.guard]
  · rw [step _ _ (separate (by omega) (by decide) (.inl (hi.trans (by decide)))),
      ready.table]
  exact separate (by omega) (by decide) (.inl (hi.trans (by decide)))

/-- The closure captures the original channel and full eight-byte slice. -/
def ReleaseData (m : Memory) (p : Word) : Prop :=
  readLE m (p + 8) 8 = channel ∧ readLE m (p + 16) 8 = buffer ∧
  readLE m (p + 24) 8 = 8 ∧ readLE m (p + 32) 8 = 8

/-- The reached disarmed closure has exactly the original arguments. -/
theorem ActiveDefer.release (active : ActiveDefer m) :
    ReleaseData (deferSaved m serializerSP 0 0) (serializerSP + 88) := by
  obtain ⟨_, _, chan, ptr, len, cap, _⟩ := active
  have frame := deferSaved_frame m serializerSP 0 0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))]
  exacts [chan, ptr, len, cap]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
