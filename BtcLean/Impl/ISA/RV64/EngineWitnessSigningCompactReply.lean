import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactRequest

/-!
  # The SHA response to the actual RV64 count update

  Checked claims:
  * The receiver represents the measured prefix followed by the transmitted bytes.
  * The call preserves the serializer code, guard and live method slot.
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

/-- A writer response changes only the lower stack, four spill words and
the receiver. These regions lie within the original driver's frame. -/
theorem ShaWriteGrant.driver (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    HashFrame s.mem t.mem := by
  have limit := hi.trans (by decide : serializerSP.toNat ≤ driverSP.toNat + 152)
  have frame := reply.frame
  rw [top, obj] at frame
  intro x k stack data
  have spills := stack.storeField (sp.toNat - 0x7000 + 8) 32 (by omega)
  have eq : (0x7000 : Word) + word (sp.toNat - 0x7000 + 8) = sp + 8 := by
    change word 0x7000 + word _ = sp + 8
    unfold word
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
    rfl
  rw [eq] at spills
  exact frame x k (stack.storeField 0 _ (by omega)) spills data

/-- The actual SHA update leaves the same writer available for
the next transmission with the appended stream. -/
theorem WireWriter.afterWrite (ready : WireWriter s.mem prior)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    WireWriter t.mem (prior ++ payload) := by
  have frame := reply.driver top obj lo hi
  have kept := frame.kept
  refine ⟨SigningSerial.after ready.linked kept, ready.methods.after kept, ready.pool.after kept,
    ?_, ?_, ready.fresh, obj ▸ reply.stream⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), ready.guard]
  rw [frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), ready.table]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
