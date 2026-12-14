import BtcLean.Impl.ISA.X86.EngineWitnessEncodingSlice

/-!
  # Argument readbacks at the x86-64 signature encoding call

  Checked claims:
  * The bound hash type and original arguments remain in their
    actual spill slots with both calls linked.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

/-- Caller fields used by parseBaseSigAndPubkey after the checks. -/
def EncodingSaved (out : State) (m : Memory) (method : UInt8) : Prop :=
  (readLE m (valueFrame + 92) 4).truncate 32 = method.toBitVec.zeroExtend 32 ∧
  readLE m (valueFrame + 96) 8 = out.regs 6 + (-1) ∧
  readLE m (valueFrame + 128) 8 = out.regs 5 ∧
  readLE m (valueFrame + 136) 8 = btcdAMD64ParseBaseSigVerifierBase + 118 ∧
  readLE m (valueFrame + 144) 8 = out.regs 0 ∧
  readLE m (valueFrame + 152) 8 = out.regs 3 ∧
  readLE m (valueFrame + 160) 8 = out.regs 1 ∧
  readLE m (valueFrame + 168) 8 = out.regs 7 ∧
  readLE m (valueFrame + 184) 8 = out.regs 8 ∧
  readLE m (valueFrame + 192) 8 = out.regs 9

/-- The new return link, original method byte and saved inputs can be read
back after the checked call. -/
theorem encodingSaved {method : UInt8}
    (call : EncodingCall permissions valueFrame out t)
    (byte : readLE out.mem (out.regs 7 + (out.regs 6 + (-1))) 1 =
      method.toBitVec.zeroExtend 64)
    (link : readLE out.mem (valueFrame + 136) 8 = btcdAMD64ParseBaseSigVerifierBase + 118) :
    readLE t.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧
      EncodingSaved out t.mem method := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := call
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [mem, encodingStack, EncodingSaved, DisjointRead.read_store, Scan.read_eight,
      Btcd.RiscV.readLE_store32, valueFields, valueSpills, valueSaved, byte, link,
      true_and]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [BitVec.zeroExtend, BitVec.truncate]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
