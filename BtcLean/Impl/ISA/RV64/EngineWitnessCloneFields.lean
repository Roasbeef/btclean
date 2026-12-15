import BtcLean.Impl.ISA.RV64.EngineWitnessCloneLocal

/-!
  # Readback of the local transaction

  Checked claims:
  * The version and lock time are exactly the two measured low words.
  * The tables point to the two allocations and preserve both counts.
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

private theorem lowFour (m : Memory) (x : Word) :
    (readLE m x 4).truncate 32 = (readLE m x 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

private theorem writtenFour (m : Memory) (x y : Word) :
    readLE (storeLE 4 m x y) x 4 = (y.truncate 32).zeroExtend 64 := by
  have addr (j : Nat) : x + word j - x = word j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

private theorem fresh (array : Word)
    (version : readLE m (window 0 + 8) 8 = body.version.toBitVec.zeroExtend 64)
    (lock : readLE m (window 0 + 8 + 56) 8 = body.lockTime.toBitVec.zeroExtend 64)
    (input : readLE m (cloneSP + 224) 8 = TxCopy.inputTable)
    (n : readLE m (cloneSP + 64) 8 = word body.inputs.val.length)
    (k : readLE m (cloneSP + 56) 8 = word body.outputs.val.length)
    (output : array = CloneArray.outPtrs.address body.outputs.val.length) :
    CloneLocal body (cloneHeader m cloneSP (window 0 + 8) array) := by
  constructor
  all_goals simp (disch := decide) only [cloneHeader, DisjointRead.read_field,
    Scan.read_eight, writtenFour, input, output, n, k]
  · rw [lowFour, version]
    simp only [BitVec.truncate_eq_setWidth, Nat.reduceLeDiff,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hj,
      show j < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]
  rw [lowFour, lock]
  simp

/-- The two actual allocated table addresses and the retained transaction
words supply every local field after the clear and all eight writes. -/
theorem ClonePair.fields {first second : Memory}
    (entry : CloneAt body i method ptr code t c)
    (start : CloneReserve body.inputs.val.length c a)
    (pair : ClonePair body entry.space first second a b u v) :
    CloneLocal body (cloneLocal v.mem (v.regs 10)) := by
  have frame := start.kept.trans pair.kept
  have version := entry.tx.version
  have lock := entry.tx.lockTime
  rw [entry.call.arg] at version lock
  obtain ⟨input, n, k, _⟩ := pair.saved entry start
  apply fresh
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact (frame.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans version
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact (frame.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans lock
  · simp (disch := decide) only [DisjointRead.read_field, input]
  · simp (disch := decide) only [DisjointRead.read_field, n]
  · simp (disch := decide) only [DisjointRead.read_field, k]
  exact pair.outputs.ptr

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
