import BtcLean.Impl.ISA.X86.EngineWitnessCloneArray

/-!
  # The exact x86-64 copy allocation spans

  Checked claims:
  * The requested byte count fits one length word. Empty replies
    share one nonnil pointer and grant no new permissions.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

namespace CloneArray

variable {site : CloneArray} {n : Nat} {p : Permissions} {m scratch : Memory}

/-- The width times the measured count fits one unsigned length word. -/
theorem size (small : n ≤ site.limit) :
    (word (site.width * n)).toNat = site.width * n := by
  have full := fits small
  have positive : 0 < site.base.toNat := by cases site <;> decide
  exact Nat.mod_eq_of_lt (by omega)

/-- Empty slices may use the common nonnil placeholder. They confer
no additional readable, writable or executable byte. -/
theorem empty (space : TxCopy.Allocation p site.base (site.width * 0)) :
    space.grant.Within p := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  all_goals
    rintro x (prior | ⟨i, lt, _⟩)
    · exact prior
    simp at lt

/-- The actual returned address is aligned and has precisely the
requested extent, even if the extent is empty. -/
theorem returned (small : n ≤ site.limit) (space : TxCopy.Allocation p site.base (site.width * n)) :
    Allocated space.grant (bufferKeep cloneSP site.base) cloneSP (site.address n)
      (site.width * n) := by
  by_cases zero : n = 0
  · subst n
    rw [address, ite_eq_left rfl]
    exact ⟨⟨by decide,
      ⟨by rw [Nat.mul_zero]; decide, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩,
      ⟨by rw [Nat.mul_zero]; decide, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩⟩,
      ⟨by rw [Nat.mul_zero]; decide, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩, by decide,
      fun _ _ => Nat.zero_le _⟩
  rw [address, ite_eq_right zero]
  exact storage small space

end CloneArray

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
