import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCompared
import BtcLean.Impl.ISA.RV64.ExecuteEqualStore

/-!
  # Recovering the RV64 comparison frame

  Checked claims:
  * The two removals retain the old array, its capacity and
    the caller-protected code, scripts and static data.
  * The frame still holds the saved engine and all three links.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The only changes before the comparison result are writes to
the handler stack and the decrease in the engine's depth. -/
theorem Compared.read (seen : Compared h key v t)
    (away : DisjointRead nipSP 352 x n)
    (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE t.mem x n = readLE v.mem x n := by
  rw [seen.2.2.2.2.1, afterDigestRead v.mem away depth]

/-- The checked pops keep all protected static regions available. -/
theorem Compared.kept (seen : Compared h key v t) :
    Core.Heap.Preserved live old 296 v.mem t.mem := by
  have engine : Allocated permissions live old (window 0) 440 :=
    Before.allocate (fun _ h => h.1.trans_le (by decide)) (by decide) (by decide)
  intro a n held gap
  exact seen.read (outside (by decide) (by decide) held gap)
    ((engine.apart held).storeField 296 8 (by decide))

/-- The main stack still has its original array and capacity at depth two. -/
theorem Compared.main (seen : Compared h key v t)
    (head : SliceAt v.mem (window 0 + 288) (window 2) 4 1003) :
    SliceAt t.mem (window 0 + 288) (window 2) 2 1003 := by
  refine ⟨(seen.read ?_ ?_).trans head.1, seen.2.2.2.2.2.1, (seen.read ?_ ?_).trans head.2.2⟩
  all_goals apply separate <;> decide

/-- All slots used after the comparison retain their original caller values. -/
theorem Compared.saved (seen : Compared h key v t) :
    readLE t.mem (equalSP + 160) 8 = window 0 ∧
    readLE t.mem equalSP 8 = btcdRV64OpcodeEqualVerifyBase + 54 ∧
    readLE t.mem (verifySP + 56) 8 = record btcdRV64OpcodesBase 136 ∧
    readLE t.mem (verifySP + 88) 8 = window 0 ∧
    readLE t.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632 ∧
    readLE t.mem (dispatchBase old) 8 = readLE v.mem (dispatchBase old) 8 := by
  rw [seen.2.2.2.2.1]
  unfold afterDigestPop beforeDigestPop equalSaved afterCommitment nippedAt equalFrame
    equalSpills verifyFrame verifySpills
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 7
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 8
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 10
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 9
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 12
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [DisjointRead.read_store]


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
