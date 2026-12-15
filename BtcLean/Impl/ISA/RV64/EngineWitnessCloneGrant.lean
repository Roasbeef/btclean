import BtcLean.Impl.ISA.RV64.EngineWitnessCloneArray

/-!
  # Exact storage for each RV64 transaction copy allocation

  The four calls use the same stack interval and distinct fresh
  buffers. Empty output tables and rows share a nonnil placeholder.
  A zero-length request grants no new access.

  Checked claims:
  * The requested size, including zero, fits the designated region.
  * The caller keeps every earlier byte outside the private stack.
  * A zero-count response does not change any permission.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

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
theorem returned (space : TxCopy.Allocation p site.base (site.width * n)) :
    Allocated space.grant (bufferLive cloneSP site.base) cloneSP (site.address n)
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
  exact storage space

/-- The returned array is zeroed and all prior objects and caller
frames below the allocation but outside private scratch stay live. -/
theorem keeps (small : n ≤ site.limit) (space : TxCopy.Allocation p site.base (site.width * n)) :
    Keeps (bufferLive cloneSP site.base) m
      (bufferHeap cloneSP (site.address n) (word (site.width * n)) scratch m) := by
  intro x kept
  have one : Span (bufferLive cloneSP site.base) x 1 := by
    refine ⟨x.isLt, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa [word]
  have gap : site.width * n ≤ (x - site.address n).toNat := by
    simpa [word] using (returned space).apart one 0 (by decide)
  simp only [bufferHeap, LegacyBuffer.clear, LegacyBuffer.replace, size small,
    ite_eq_right (Nat.not_lt.mpr gap), ite_eq_right (Nat.not_lt.mpr kept.2)]

end CloneArray

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
