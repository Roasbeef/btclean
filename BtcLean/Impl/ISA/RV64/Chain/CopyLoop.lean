import BtcLean.Impl.ISA.RV64.Chain.CopyBytes

/-!
  # A byte loop with any registers

  `leads_copyBytes` is about one choice of registers. Here a predicate says which registers point to
  the next byte.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {d src head done : Word}
  {data : List UInt8} {start heap : Memory}

/-- The rounds from the byte `i` on. -/
private theorem loopRounds {R : Nat → (Nat → Word) → Prop} {i j : Nat}
    (more : i + (j + 1) = data.length)
    (round : ∀ i u heap, i < data.length → Frozen p start heap →
      Shown p.readable 1 (src + BitVec.ofNat 64 i, 1) →
      Owned p.readable p.writable 1 (d + BitVec.ofNat 64 i, 1) → R i u →
      Leads p lib ⟨head, u, heap⟩ fun t =>
        t.pc = (if d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 data.length then done
          else head) ∧ Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
        readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
        R (i + 1) t.regs)
    (old : Frozen p start heap) (source : Shown p.readable 1 (src, data.length))
    (same : Spells src data heap) (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (written : Written d data i heap) (now : R i u) :
    Leads p lib ⟨head, u, heap⟩ (Reached done fun q out => Changes [(d, data.length)] heap out ∧
      Spells d data out ∧ R data.length q) := by
  induction j using Nat.strong_induction_on generalizing i u heap with
  | _ j ih =>
  have to_ := owned_slice dst (o := i) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 i, 1) (d, data.length) := part_slice (by omega)
  refine (round i u heap (by omega) old (shown_slice source (by omega)) to_ now).bind ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, read, now⟩
  dsimp only at at_ stores read now
  subst at_
  have next := written.next (by omega) (by omega) same stores read
  have changes : Changes [(d, data.length)] heap out := changes_parts stores (by simpa using part)
  have still := changes_frozen (p := p) stores (by simpa using to_.write)
  by_cases last : i + 1 = data.length
  · rw [ite_eq_left (by rw [last])]
    rw [last] at next now
    exact reached ⟨changes, fun k lt => next k lt lt, now⟩
  · rw [ite_eq_right (offsets_ne (by omega) (by omega))]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine (ih j (Nat.lt_succ_self j) (i := i + 1) (by omega) (old.trans still)
      (same.copied (changes_copy changes (by simpa using gap))) next now).mono ?_
    rintro t ⟨at_, rest, all, last⟩
    exact ⟨at_, changes.trans rest, all, last⟩

/-- The whole loop. The premise `round` is one round of the code at `head`, and `R i` says what the
registers are before the byte `i`. -/
theorem leads_copyLoop {R : Nat → (Nat → Word) → Prop} (some : 0 < data.length)
    (round : ∀ i u heap, i < data.length → Frozen p start heap →
      Shown p.readable 1 (src + BitVec.ofNat 64 i, 1) →
      Owned p.readable p.writable 1 (d + BitVec.ofNat 64 i, 1) → R i u →
      Leads p lib ⟨head, u, heap⟩ fun t =>
        t.pc = (if d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 data.length then done
          else head) ∧ Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
        readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
        R (i + 1) t.regs)
    (source : Shown p.readable 1 (src, data.length)) (same : Spells src data start)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (first : R 0 u) :
    Leads p lib ⟨head, u, start⟩ (Reached done fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧ R data.length q) := by
  obtain ⟨j, more⟩ : ∃ j, 0 + (j + 1) = data.length := ⟨data.length - 1, by omega⟩
  exact loopRounds more round .refl source same gap dst wrap written_zero first

end BtcLean.Impl.ISA.RV64.Chain
