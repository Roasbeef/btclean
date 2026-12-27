import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey

/-!
  # Slices of outpoints in btcd's memory

  Checked claims:
  * `OutPointsAt.at_`: the place of one of the outpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The slice at `a` has these outpoints. No function changes it. -/
structure OutPointsAt (G : Program) (S : Given) (a : Word) (os : List OutPoint) : Prop where
  /-- It can be read. -/
  shown : Shown G.p.readable 4 (a, 36 * os.length)
  /-- No function changes it. -/
  own : Within S.I (a, 36 * os.length)
  /-- The outpoints. -/
  keys : ∀ (i : Nat) (lt : i < os.length),
    keyAt S.start (a + BitVec.ofNat 64 (36 * i)) 36 = spendKey os[i]
  /-- Their number is small. -/
  few : os.length < 2 ^ 31

variable {G : Program} {S : Given} {m : Memory} {a : Word} {os : List OutPoint} {i : Nat}

/-- The place of one of the outpoints. -/
theorem OutPointsAt.at_ (h : OutPointsAt G S a os) (lt : i < os.length)
    (still : Still S.I S.start m) :
    Within S.I (a + BitVec.ofNat 64 (36 * i), 36) ∧
      Shown G.p.readable 1 (a + BitVec.ofNat 64 (36 * i), 36) ∧
      keyAt m (a + BitVec.ofNat 64 (36 * i)) 36 = spendKey os[i] := by
  have few := h.few
  have off : (BitVec.ofNat 64 (36 * i) - 0).toNat = 36 * i := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega
  have near : (BitVec.ofNat 64 (36 * i) - 0).toNat + 36 ≤ 36 * os.length := by omega
  have own : Within S.I (a + BitVec.ofNat 64 (36 * i), 36) := h.own.part (part_of .add .base near)
  exact ⟨own, ⟨Nat.mod_one _, span_of .add .base near h.shown.read⟩,
    (key_same fun x hit => still x (own x hit)).trans (h.keys i lt)⟩

end BtcLean.Impl.ISA.RV64.Go
