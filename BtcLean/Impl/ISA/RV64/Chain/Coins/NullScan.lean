import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Impl.ISA.RV64.Chain.NullPoint
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The search for a nonzero byte in an outpoint hash

The compiler has put `CTransaction::IsCoinBase` into several functions. Each copy
looks at the 32 bytes of the hash of the first input, four bytes in one round.

Checked claims:

* `number_mark`: the test for a number with all bits set.
* `coinbase_point_iff`: a transaction is a coinbase when it has one input record and that
  record has the bytes of the null outpoint.
* `leads_nullEnd`, `leads_nullScan`: the loop finds a nonzero byte, or all bytes are zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {a b next stop : Word} {out : State → Prop} {m : Memory}
  {u : Nat → Word} {cur : Nat} {kept : List Nat}

/-- A number of 32 bits has all bits set when its extension has. -/
theorem number_mark {v : Word} (clip : (v.setWidth 32).setWidth 64 = v) :
    BitVec.signExtend 64 (BitVec.setWidth 32 v) = 18446744073709551615#64 ↔ v = 4294967295#64 := by
  constructor <;> intro eq <;> bv_decide

/-- The coinbase test on the records in memory. -/
theorem coinbase_point_iff {tx : Tx} (rows : Rows p (InputAt p) 104 b tx.body.inputs.val m) :
    tx.Coinbase ↔ tx.body.inputs.val.length = 1 ∧ NullPoint m b := by
  unfold Tx.Coinbase
  split
  · rename_i x eq
    rw [eq] at rows ⊢
    rw [← null_iff rows.1]
    simp
  · rename_i no
    simp only [false_iff, not_and]
    intro one
    obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp one
    exact absurd eq (no x)

/-- The state after the round `i` of the search at `b`. After a nonzero byte the state has
the property `out`. -/
def ScanRound (next : Word) (out : State → Prop) (stop b : Word) (cur : Nat) (kept : List Nat)
  (i : Nat) (u : Nat → Word)
    (m : Memory) (t : State) : Prop :=
  t.mem = m ∧ Keeps kept t.regs u ∧
    ((out t ∧ ∃ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 ≠ 0#64) ∨
      (∀ j < 4, readLE m (b + BitVec.ofNat 64 (4 * i + j)) 1 = 0#64) ∧
        t.regs cur = b + BitVec.ofNat 64 (4 * (i + 1)) ∧ t.pc = if i = 7 then stop else next)

/-- The search of the first nonzero byte, with the pointer at the end. -/
theorem leads_nullEnd (round : ∀ i < 8, ∀ w, Keeps kept w u → w cur = b + BitVec.ofNat 64 (4 * i) →
      Leads p lib ⟨next, w, m⟩ (ScanRound next out stop b cur kept i w m))
    (start : u cur = b) : Leads p lib ⟨next, u, m⟩ fun t => t.mem = m ∧ Keeps kept t.regs u ∧
      ((out t ∧ ∃ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 ≠ 0#64) ∨
        t.pc = stop ∧ t.regs cur = b + 32#64 ∧
          ∀ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) := by
  suffices claim : ∀ k i, i + k = 7 → ∀ w, Keeps kept w u → w cur = b + BitVec.ofNat 64 (4 * i) →
      (∀ j < 4 * i, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) →
      Leads p lib ⟨next, w, m⟩ fun t => t.mem = m ∧ Keeps kept t.regs u ∧
        ((out t ∧ ∃ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 ≠ 0#64) ∨
          t.pc = stop ∧ t.regs cur = b + 32#64 ∧
            ∀ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) by
    exact claim 7 0 rfl u (fun _ _ => rfl) (by rw [start]; exact (BitVec.add_zero b).symm)
      fun j no => absurd no (Nat.not_lt_zero j)
  intro k
  induction k with
  | zero =>
    intro i eq w same at_ zeros
    obtain rfl : i = 7 := eq
    refine (round 7 (by decide) w same at_).mono ?_
    rintro ⟨pc, q, heap⟩ ⟨rfl, same', done | ⟨more, end_, pc⟩⟩
    · exact ⟨rfl, fun k mem => (same' k mem).trans (same k mem), .inl done⟩
    · refine ⟨rfl, fun k mem => (same' k mem).trans (same k mem), .inr ⟨pc, end_, fun j lt => ?_⟩⟩
      by_cases low : j < 28
      · exact zeros j low
      · have := more (j - 28) (by omega)
        rwa [show 4 * 7 + (j - 28) = j by omega] at this
  | succ k ih =>
    intro i eq w same at_ zeros
    refine (round i (by omega) w same at_).bind ?_
    rintro ⟨pc, q, heap⟩ ⟨rfl, same', done | ⟨more, at', pc⟩⟩
    · exact .done ⟨rfl, fun k mem => (same' k mem).trans (same k mem), .inl done⟩
    · dsimp only at at' pc same'
      rw [ite_eq_right (by omega)] at pc
      subst pc
      refine ih (i + 1) (by omega) q (fun k mem => (same' k mem).trans (same k mem)) at'
        fun j lt => ?_
      by_cases low : j < 4 * i
      · exact zeros j low
      · have := more (j - 4 * i) (by omega)
        rwa [show 4 * i + (j - 4 * i) = j by omega] at this

/-- The search of the first nonzero byte. -/
theorem leads_nullScan (round : ∀ i < 8, ∀ w, Keeps kept w u → w cur = b + BitVec.ofNat 64 (4 * i) →
      Leads p lib ⟨next, w, m⟩ (ScanRound next out stop b cur kept i w m))
    (start : u cur = b) : Leads p lib ⟨next, u, m⟩ fun t => t.mem = m ∧ Keeps kept t.regs u ∧
      ((out t ∧ ∃ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 ≠ 0#64) ∨
        t.pc = stop ∧ ∀ j < 32, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) :=
  (leads_nullEnd round start).mono fun _ ⟨mem, same, rest⟩ =>
    ⟨mem, same, rest.imp_right fun ⟨at_, _, zeros⟩ => ⟨at_, zeros⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
