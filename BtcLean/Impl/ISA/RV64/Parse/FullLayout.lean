import BtcLean.Impl.ISA.RV64.Parse.InputLayout
import BtcLean.Impl.ISA.RV64.Parse.ReadItems

/-!
  # Input records with their witness stacks on RV64

  Core reads the inputs first and the witness stacks later, into the same
  records.

  Checked claims:
  * `Made.body`: a record that the reader of the inputs has built is an input
    and an empty header for the witness stack.
  * `made_full`: an input and a finished witness stack behind it are a finished
    record.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- An input record without its witness stack. -/
def bodyLayout : RowLayout TxIn where
  holds := InputAt
  step := 104
  live i := i < 36 ∨ 40 ≤ i ∧ i < 76
  mono := Tighter.input

/-- An input record with its witness stack. -/
def fullLayout : RowLayout SegwitInput where
  holds p a x m := InputAt p a x.input m ∧ stackLayout.holds p (a + 80#64) x.witness.val m
  step := 104
  live i := i < 36 ∨ 40 ≤ i ∧ i < 76 ∨ 80 ≤ i
  mono := fun t h => ⟨t.input h.1, stackLayout.mono t h.2⟩

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a : Word} {x : TxIn}
  {w : CountedList (CountedList UInt8)} {m : Memory}

/-- The input and the empty header. -/
theorem Made.body (h : Made H inputLayout far a x m) :
    Made H bodyLayout far a x m ∧ readLE m (a + 80#64) 8 = 0#64 ∧
      readLE m (a + 80#64 + 8#64) 8 = 0#64 ∧ readLE m (a + 80#64 + 16#64) 8 = 0#64 := by
  obtain ⟨zero, parts, fresh, all⟩ := h
  exact ⟨⟨trivial, parts, fresh, fun b out record moved keep => all b out record moved keep⟩,
    by rw [BitVec.add_assoc, BitVec.add_assoc]; exact zero_header zero⟩

/-- The input and its witness stack. -/
theorem made_full (body : Made H bodyLayout far a x m)
    (stack : Made H stackLayout far (a + 80#64) w.val m) :
    Made H fullLayout far a ⟨x, w⟩ m := by
  obtain ⟨_, one, fresh, all⟩ := body
  obtain ⟨_, two, fresh', all'⟩ := stack
  refine ⟨trivial, fun y => one y ∨ two y, fun y own => own.elim (fresh y) (fresh' y),
    fun b out record moved keep => ⟨?_, ?_⟩⟩
  · refine Tighter.input (shut_tighter ?_) (all b out record (fun i lt own => moved i lt ?_)
      fun y own => keep y (.inl own))
    · rintro y (own | hit)
      · exact .inl (.inl own)
      · exact .inr hit
    · exact own.imp_right .inl
  · have record : Shown p.readable 8 (b, 104) := record
    have part : Part (b + 80#64, 24) (b, 104) := part_slice (o := 80) (by decide)
    have inner : Shown p.readable 8 (b + 80#64, 24) := ⟨by
      have := record.aligned
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
      omega, (shown_slice (o := 80) record (by decide)).read⟩
    refine stackLayout.mono (shut_tighter ?_) (all' _ out inner (fun i lt _ => ?_)
      fun y own => keep y (.inr own))
    · rintro y (own | hit)
      · exact .inl (.inr own)
      · exact .inr (part y hit)
    · have lt : i < 24 := lt
      have byte := moved (80 + i) (by change 80 + i < 104; omega) (.inr (.inr (by omega)))
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte

end BtcLean.Impl.ISA.RV64.Parse
