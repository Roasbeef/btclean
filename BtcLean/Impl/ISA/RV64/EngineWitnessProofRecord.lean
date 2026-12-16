import BtcLean.Impl.ISA.RV64.ExecuteProofInvoke
import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReturn

/-!
  # The local RV64 verification record

  Checked claims:
  * All thirteen words fit within the cleared record.
  * The initial tag remains zero when the four slice headers are installed.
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

/-- The embedded verifier starts at the original handler's slot 440. -/
def proofReceiver : Word := checkSigSP + 440

/-- The verification record lies above the incoming digest argument area. -/
def proofRecord : Word := removalSP + 56

/-- The record contains four three-word headers after the one-word tag. -/
def proofPrepared (m : Memory) (r : Nat → Word) : Memory :=
  let m := proofBlank m removalSP
  let m := proofCopy m removalSP 64 (proofReceiver + 56)
  let m := proofCopy m removalSP 88 (proofReceiver + 32)
  let m := proofCopy m removalSP 112 (proofReceiver + 32)
  proofHash m removalSP r

/-- Clearing and filling the record changes only those 104 bytes. -/
theorem proofPrepared_frame {r : Nat → Word} :
    Framed m (proofPrepared m r) proofRecord 104 := by
  unfold proofPrepared proofRecord
  intro a n gap
  rw [proofHash_frame _ _ gap, proofCopy_frame (by decide) (by decide) _ _ gap,
    proofCopy_frame (by decide) (by decide) _ _ gap,
    proofCopy_frame (by decide) (by decide) _ _ gap, proofBlank_frame _ _ gap]

/-- The first byte is still zero when the dispatch code inspects it. -/
theorem proofPrepared_tag {r : Nat → Word} : readLE (proofPrepared m r) proofRecord 1 = 0 := by
  unfold proofPrepared proofHash proofCopy proofBlank proofRecord
  iterate 24 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  simp [readLE, storeLE]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
