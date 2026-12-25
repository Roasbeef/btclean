import BtcLean.Impl.ISA.RV64.KeyPathLeft
import BtcLean.Impl.ISA.SliceAtMoved
import BtcLean.Impl.ISA.TaprootWitness

/-!
  # The annex among the items of a witness in memory on RV64

  verifyWitnessProgram looks at the first byte of the last item. The rule of
  Script looks at the last element of the witness.

  Checked claims:
  * For a witness of at least two items in memory, the function leaves as many
    items as the rule leaves after it removes the annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Taproot (annex_empty annex_item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (annex? annexTag stripAnnex stripAnnex_of_annex?_eq_none
  stripAnnex_of_annex?_eq_some)

variable {p : Permissions} {I : Word → Prop} {m : Memory} {vm wit : Word}
  {witness : List (List UInt8)} {bytes : List UInt8}

/-- The function leaves the items that the rule leaves. -/
theorem keptOf (two : 2 ≤ witness.length) (last : witness.getLast? = some bytes)
    (item : SliceAt (fun x => p.readable x ∧ I x) m (lastRow wit witness.length) bytes) :
    ∃ data len cap, Kept p I m vm wit witness.length (stripAnnex witness).length data len cap := by
  by_cases empty : bytes = []
  · subst empty
    rw [stripAnnex_of_annex?_eq_none (annex_empty last)]
    exact ⟨0, 0, 0, .inr ⟨two, .inl ⟨rfl, .inl item.size⟩⟩⟩
  have some' : 0 < bytes.length := List.length_pos_iff.mpr empty
  have first : Span (fun x => p.readable x ∧ Wide I vm x)
      (readLE m (lastRow wit witness.length) 8) 1 := by
    have h := item.span.field 0 1 (by omega)
    rw [show readLE m (lastRow wit witness.length) 8 + BitVec.ofNat 64 0 = _ from
      BitVec.add_zero _] at h
    exact h.mono fun _ h => ⟨h.1, .inl h.2⟩
  have byte : m (readLE m (lastRow wit witness.length) 8) = bytes[0].toBitVec := by
    have h := item.byte 0 some'
    rwa [show readLE m (lastRow wit witness.length) 8 + word 0 = _ from BitVec.add_zero _] at h
  have tag : readLE m (readLE m (lastRow wit witness.length) 8) 1 = 0x50 ↔
      bytes[0] = annexTag := by
    generalize readLE m (lastRow wit witness.length) 8 = a at byte ⊢
    generalize bytes[0] = b at byte ⊢
    have wide : readLE m a 1 = b.toBitVec.zeroExtend 64 := by simp [readLE, byte]
    rw [wide]
    constructor
    · intro h
      refine UInt8.eq_of_toBitVec_eq ?_
      have := congrArg (BitVec.setWidth 8) h
      simpa [annexTag] using this
    · rintro rfl
      decide
  have rule := annex_item two last some'
  by_cases annex : bytes[0] = annexTag
  · rw [ite_eq_left annex] at rule
    rw [stripAnnex_of_annex?_eq_some rule, List.length_dropLast]
    refine ⟨_, _, _, .inr ⟨two, .inr ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_, first, tag.mpr annex⟩⟩⟩
    rw [item.size]
    intro zero
    have none_ : (word bytes.length).toNat = 0 := congrArg BitVec.toNat zero
    rw [item.small] at none_
    omega
  rw [ite_eq_right annex] at rule
  rw [stripAnnex_of_annex?_eq_none rule]
  exact ⟨0, 0, 0, .inr ⟨two, .inl ⟨rfl, .inr ⟨first, fun h => annex (tag.mp h)⟩⟩⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
