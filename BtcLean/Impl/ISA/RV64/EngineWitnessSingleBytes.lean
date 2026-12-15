import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReply

/-!
  # The actual bytes of the RV64 SINGLE constant

  Checked claims:
  * Only byte zero changes after the allocation.
  * The full returned slice reads as the independent 32-byte constant.
  * The outer link and caller objects survive all six signing stores.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 32768

variable {i : Nat} {sig h bytes : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v : State} {offset : Word}

variable {a b : State} {scratch : Memory}

/-- Setting byte zero of the fresh array gives the exact serialized
constant used for the missing-output case. -/
theorem SingleGrant.digest (grant : SingleGrant scratch a b) :
    ShaReply.argument (storeLE 1 b.mem singlePtr 1) singlePtr 32 = Sighash.one.bytes := by
  rw [Sighash.one_bytes]
  apply ShaReply.reads (by decide) (by decide)
  rintro (_ | i) hi
  · rfl
  have small : i + 1 < 32 := by simpa using hi
  have off : (word (i + 1)).toNat = i + 1 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [storeLE, show (singlePtr + word (i + 1) - singlePtr) = word (i + 1) by
    rw [BitVec.add_comm, BitVec.add_sub_cancel], off, ite_eq_right (by omega), grant.clear _ small]
  rw [List.getElem_cons_succ, List.getElem_replicate]
  rfl

/-- The final byte store preserves all protected immutable data. -/
theorem singleKeeps :
    Core.Heap.Preserved live old 296 m (storeLE 1 m singlePtr 1) := by
  have block : Storage live permissions.readable singlePtr 1 :=
    ⟨by decide, readable (by decide), interval (by decide) (fun _ lo _ alive =>
      Nat.not_lt_of_le ((show 0x4000000 ≤ singlePtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held _ => (block.apart held).flip.read_store _ _

/-- The base verifier's link and all earlier untouched caller data
are outside the signing routine's four incoming argument writes. -/
def SigningUpper (m heap : Memory) : Prop :=
  ∀ x n, removalSP.toNat ≤ x.toNat → x.toNat + n ≤ singlePtr.toNat →
    DisjointRead (removalSP + 8) 48 x n → readLE heap x n = readLE m x n

/-- The checked signing prologue does not alter the protected caller reads. -/
theorem SigningCut.upper (cut : SigningCut u v offset) : SigningUpper u.mem v.mem := by
  intro x n lo hi gap
  have sep : DisjointRead signingSP 240 x n :=
    separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo))
  erw [cut.mem, signingSaved, show signingSP + 248 = removalSP + 8 + 0 by decide,
    show signingSP + 272 = removalSP + 8 + 24 by decide,
    show signingSP + 280 = removalSP + 8 + 32 by decide,
    show signingSP + 288 = removalSP + 8 + 40 by decide,
    (sep.storeField 52 4 (by decide)).read_store, (gap.storeField 40 8 (by decide)).read_store,
    (gap.storeField 32 8 (by decide)).read_store, (gap.storeField 24 4 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store, (sep.storeField 0 8 (by decide)).read_store]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
