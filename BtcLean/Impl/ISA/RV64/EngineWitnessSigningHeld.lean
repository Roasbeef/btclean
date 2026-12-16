import BtcLean.Impl.ISA.RV64.EngineWitnessSigningGrant

/-!
  # Retaining the ordinary signing transaction

  The allocator uses private stack and the result array. The
  subsequent writer setup may also update the temporary above the
  working transaction.

  Checked claims:
  * The exact allocator effect is confined to these regions.
  * Their union lies below every copied table and row.
  * All original script and code regions remain protected.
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

variable {w : State}

/-- The working message is sandwiched between the available stack
areas. A separate fresh allocation can hold the resulting digest. -/
def SigningHeld (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead 0x7000 (signingSP.toNat - 0x7000 + 72) x n →
    DisjointRead (signingSP + 136) 104 x n →
    DisjointRead singlePtr 32 x n → readLE heap x n = readLE m x n

/-- Consecutive writes in the three regions retain the same reads. -/
theorem SigningHeld.trans (a : SigningHeld m heap) (b : SigningHeld heap scratch) :
    SigningHeld m scratch :=
  fun x n u v w => (b x n u v w).trans (a x n u v w)

/-- All potential stores end below the four allocated transaction arrays. -/
theorem SigningHeld.low (held : SigningHeld m heap) :
    Framed m heap 0x7000 (0x4070000 - 0x7000) := by
  intro x n gap
  exact held x n (gap.storeField 0 _ (by decide))
    (gap.storeField (signingSP.toNat - 0x7000 + 136) _ (by decide))
    (gap.storeField (singlePtr.toNat - 0x7000) _ (by decide))

/-- The original memory outside the caller stack and its fresh heap
objects survives the ordinary allocation and later temporary stores. -/
theorem SigningHeld.kept (held : SigningHeld m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe)
    (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ singlePtr.toNat := by decide
  have size : singlePtr.toNat + 32 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- The private stack may be arbitrary below the saved link. The
only other modification is clearing the 32-byte allocation. -/
theorem SigningGrant.held (ask : SigningRequest w a) (grant : SigningGrant scratch a b) :
    SigningHeld w.mem b.mem := by
  let priv : Memory := fun x =>
    if (x - 0x7000).toNat < signingSP.toNat - 0x7000 then scratch x else a.mem x
  have change : Framed a.mem priv 0x7000 (signingSP.toNat - 0x7000) := by
    intro x n gap
    induction n with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ih (fun k hk => gap k (by omega))]
      simp only [priv, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]
  intro x n below _ fresh
  rw [grant.mem]
  exact (LegacyBuffer.clear_frame priv singlePtr 32 x n fresh).trans
    ((change x n (below.storeField 0 _ (by omega))).trans (by rw [ask.mem]))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
