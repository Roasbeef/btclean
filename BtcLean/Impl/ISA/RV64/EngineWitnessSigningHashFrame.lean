import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashGrant

/-!
  # Preserving the working transaction and closure

  Checked claims:
  * Only the lower stack and fresh digest record can change.
  * These two ranges exclude every previous program image.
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

/-- The lower stack ends above the caller result and the spilled closure.
The other reserved region holds the fresh digest record. -/
def HashFrame (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead 0x7000 (driverSP.toNat - 0x7000 + 152) x n →
    DisjointRead hashPtr 120 x n → readLE heap x n = readLE m x n

/-- The two changed intervals are outside prior code and protected data. -/
theorem HashFrame.kept (held : HashFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ hashPtr.toNat := by decide
  have size : hashPtr.toNat + 120 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- The private stack may be arbitrary below the saved link. The
only other modification is clearing the 120-byte allocation. -/
theorem HashGrant.frame (ask : HashRequest w a) (grant : HashGrant scratch a b) :
    HashFrame w.mem b.mem := by
  let priv : Memory := fun x =>
    if (x - 0x7000).toNat < driverSP.toNat - 0x7000 then scratch x else a.mem x
  have change : Framed a.mem priv 0x7000 (driverSP.toNat - 0x7000) := by
    intro x n gap
    induction n with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ih (fun k hk => gap k (by omega))]
      simp only [priv, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]
  intro x n below fresh
  rw [grant.mem]
  exact (LegacyBuffer.clear_frame priv hashPtr 120 x n fresh).trans
    ((change x n (below.storeField 0 _ (by omega))).trans (by
      rw [ask.mem]
      exact driverStack_frame _ _ _ (below.storeField (driverSP.toNat - 0x7000) 152 (by decide))))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
