import BtcLean.Impl.ISA.RV64.EngineWitnessProofRecord

/-!
  # The RV64 dispatch record contents

  Checked claims:
  * The key and both DER header copies read back from the original verifier.
  * The last three words come directly from the linked digest return.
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

/-- Four header triples read back from the prepared object, in pointer,
length and capacity order. -/
theorem proofPrepared_fields {r : Nat → Word} :
    let heap := proofPrepared m r
    readLE heap (proofRecord + 8) 8 = readLE m (proofReceiver + 56) 8 ∧
    readLE heap (proofRecord + 16) 8 = readLE m (proofReceiver + 64) 8 ∧
    readLE heap (proofRecord + 24) 8 = readLE m (proofReceiver + 72) 8 ∧
    readLE heap (proofRecord + 32) 8 = readLE m (proofReceiver + 32) 8 ∧
    readLE heap (proofRecord + 40) 8 = readLE m (proofReceiver + 40) 8 ∧
    readLE heap (proofRecord + 48) 8 = readLE m (proofReceiver + 48) 8 ∧
    readLE heap (proofRecord + 56) 8 = readLE m (proofReceiver + 32) 8 ∧
    readLE heap (proofRecord + 64) 8 = readLE m (proofReceiver + 40) 8 ∧
    readLE heap (proofRecord + 72) 8 = readLE m (proofReceiver + 48) 8 ∧
    readLE heap (proofRecord + 80) 8 = r 10 ∧
    readLE heap (proofRecord + 88) 8 = r 11 ∧
    readLE heap (proofRecord + 96) 8 = r 12 := by
  dsimp only [proofPrepared, proofHash, proofCopy, proofBlank]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show proofRecord + 8 = removalSP + 64 by decide]
    iterate 9 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 13 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  · rw [show proofRecord + 16 = removalSP + 72 by decide]
    iterate 11 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 13 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 24 = removalSP + 80 by decide]
    iterate 10 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 13 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 32 = removalSP + 88 by decide]
    iterate 6 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 16 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  · rw [show proofRecord + 40 = removalSP + 96 by decide]
    iterate 8 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 16 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 48 = removalSP + 104 by decide]
    iterate 7 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 16 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 56 = removalSP + 112 by decide]
    iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 19 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  · rw [show proofRecord + 64 = removalSP + 120 by decide]
    iterate 5 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 19 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 72 = removalSP + 128 by decide]
    iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
    iterate 19 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rfl
  · rw [show proofRecord + 80 = removalSP + 136 by decide]
    erw [Scan.read_eight]
  · rw [show proofRecord + 88 = removalSP + 144 by decide]
    iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]
  · rw [show proofRecord + 96 = removalSP + 152 by decide]
    iterate 1 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    erw [Scan.read_eight]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
