import BtcLean.Impl.ISA.Spend.TxLayout

/-!
  # Transaction bytes not replaced by the constructor fixture

  The code and original script slices occupy the middle of memory.
  At the transaction, selected record and input table, the constructor
  supplies only the three input header words, three script words and
  one pointer. The other bytes come from the transaction storage.

  Checked claims:
  * A segment before a sentinel ends no later than that sentinel.
  * Every other transaction byte retains its value from the fallback.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The sentinel bounds every prior segment and can be omitted when loading them. -/
theorem before {segs : List Segment} {start : Nat} {mark : Segment}
    (ok : Segment.ordered start (segs ++ [mark]) = true) :
    Segment.ordered start segs = true ∧ start ≤ mark.start.toNat ∧
    ∀ seg ∈ segs, start ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ mark.start.toNat := by
  induction segs generalizing start with
  | nil =>
    simp only [List.nil_append, Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨rfl, ok.1.1, by simp⟩
  | cons head rest ih =>
    simp only [List.cons_append, Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    obtain ⟨sorted, bound, all⟩ := ih ok.2
    refine ⟨⟨ok.1, sorted⟩, by omega, fun seg mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨ok.1.1, bound⟩
    · have h := all seg later
      exact ⟨by omega, h.2⟩

/-- These byte offsets are populated by the stripped transaction storage. -/
def Gap (i a : Nat) : Prop :=
  a < 0x2008 ∨ (0x2020 ≤ a ∧ a < 0x4028) ∨ (0x4040 ≤ a ∧ a < 0x4060) ∨
    (0x1000000 ≤ a ∧ (a < 0x1000000 + 8 * i ∨ 0x1000000 + 8 * i + 8 ≤ a))

variable {sig pk : List UInt8} {i n : Nat} {tail : List Segment}

/-- Outside the supplied fields, the transaction bytes come from the fallback. -/
theorem gap {x : Word} {m : Memory} (valid : i < n) (fit : n ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (images : Segment.ordered 0xf000 (tail ++ [.field 0x1000000 0x4000]) = true)
    (outside : Gap i x.toNat) :
    Segment.loadWith m (SplitFixture.parts i n sig pk tail) x = m x := by
  have slot := (SequenceFixture.slot valid fit).1
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  apply Segment.outsideWith
  intro seg mem
  unfold Gap at outside
  rw [BitVec.toNat_sub]
  simp only [SplitFixture.parts, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with orig | code | rfl
  · rcases orig with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Segment.field, Segment.image, List.size_toArray, List.length_map, literal,
        Nat.reducePow, Nat.reduceMod] <;> omega
  · have within := (before images).2.2 seg code
    change 0xf000 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x1000000 at within
    omega
  · simp only [Segment.field, slot]
    omega

end BtcLean.Impl.ISA.Spend.TxFixture
