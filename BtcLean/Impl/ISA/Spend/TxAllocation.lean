import BtcLean.Impl.ISA.RV64.EngineResponderRegions
import BtcLean.Impl.ISA.RV64.Call

/-!
  # Exact permissions for a fresh transaction copy buffer

  A caller starts with its current checked permissions. Each successful
  allocation contributes only its own half-open byte range. A request
  for zero bytes gains no access.

  Checked claims:
  * An allocation cannot cover earlier readable, writable or executable data.
  * It adds the requested data span, keeps every prior permission and
    leaves the executable set unchanged.
  * An upper bound on earlier regions yields freshness above that bound.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64

/-- All accessible addresses lie below the indicated exclusive bound. -/
def Below (p : Permissions) (top : Nat) : Prop :=
  ∀ x, p.readable x ∨ p.writable x ∨ p.executable x → x.toNat < top

/-- A fresh data range has no previously accessible bytes and cannot wrap. -/
structure Allocation (p : Permissions) (a : Word) (size : Nat) : Prop where
  /-- The entire span lies outside all three current permission sets. -/
  fresh : Span (fun x => ¬p.readable x ∧ ¬p.writable x ∧ ¬p.executable x) a size

namespace Allocation

variable {p : Permissions} {a : Word} {size top : Nat}

/-- A nonwrapping request above all previous ranges is fresh. -/
theorem above (old : Below p top) (start : top ≤ a.toNat)
    (fits : a.toNat + size ≤ 2 ^ 64) : Allocation p a size := by
  refine ⟨EngineWitness.interval fits ?_⟩
  intro x lo _
  have missing : ¬ (p.readable x ∨ p.writable x ∨ p.executable x) :=
    fun ok => (old x ok).not_ge (start.trans lo)
  exact ⟨fun h => missing (.inl h), fun h => missing (.inr (.inl h)),
    fun h => missing (.inr (.inr h))⟩

/-- Grant data access at precisely the offsets of the new allocation. -/
def grant (fresh : Allocation p a size) : Permissions where
  executable := p.executable
  readable x := p.readable x ∨ ∃ i, i < size ∧ x = a + BitVec.ofNat 64 i
  writable x := p.writable x ∨ ∃ i, i < size ∧ x = a + BitVec.ofNat 64 i
  protectedCode := by
    rintro x code (old | ⟨i, hi, rfl⟩)
    · exact p.protectedCode x code old
    exact (fresh.fresh.2 i hi).2.2 code

/-- Every previously checked access is still available. -/
theorem prior (fresh : Allocation p a size) : p.Within fresh.grant :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩

/-- The newly allocated range is readable in full. -/
theorem read (fresh : Allocation p a size) : Span fresh.grant.readable a size :=
  ⟨fresh.fresh.1, fun i hi => .inr ⟨i, hi, rfl⟩⟩

/-- The newly allocated range is writable in full. -/
theorem write (fresh : Allocation p a size) : Span fresh.grant.writable a size :=
  ⟨fresh.fresh.1, fun i hi => .inr ⟨i, hi, rfl⟩⟩

/-- No byte beyond either bound becomes accessible. -/
theorem below (fresh : Allocation p a size) (old : Below p top)
    (endAt : a.toNat + size ≤ top) : Below fresh.grant top := by
  have localRange : ∀ i, i < size → (a + BitVec.ofNat 64 i).toNat < top := by
    have fits := fresh.fresh.1
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rintro x ((h | ⟨i, hi, rfl⟩) | (h | ⟨i, hi, rfl⟩) | h)
  · exact old x (.inl h)
  · exact localRange i hi
  · exact old x (.inr (.inl h))
  · exact localRange i hi
  exact old x (.inr (.inr h))

end Allocation

end BtcLean.Impl.ISA.Spend.TxCopy
