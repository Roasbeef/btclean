import BtcLean.Impl.ISA.Spend.MalformedStorage

/-!
  # Copying the two kinds of constructor error

  A failed token can first allocate a description and box a parse error.
  A later conversion boxes the error that the constructor returns. The
  lower stack range leaves both allocation windows free, so a conversion
  there can preserve the incoming string as well as the frame.

  Checked claims:
  * For any caller stack the conversion preserves live bytes and copies
    the three words outside the caller frame.
-/

namespace BtcLean.Impl.ISA.Spend.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open RV64 (Span)
open RV64.EngineWitness (window interval separate destination live copySpace copyRead copyError)
open Tokenizer

/-- Below the allocation windows, choose by string location. Otherwise
choose by the stack pointer to leave the caller frame intact. -/
def boxAddress (sp ptr : Word) : Word :=
  if sp.toNat < 0x4000000 then target ptr else destination sp

/-- The returned object is readable, disjoint from the frame and holds
all three incoming words. The copy preserves every live byte. -/
theorem copyBox {readable : Word → Prop}
    (access : ∀ {a : Word} {n : Nat}, a.toNat + n ≤ 0x4070000 → Span readable a n)
    (m : Memory) (sp src : Word) :
    let dst := boxAddress sp (readLE m (src + 8) 8)
    Keeps live m (copyError m src dst) ∧
      Copies live readable m (copyError m src dst) sp src dst := by
  intro dst
  have choice : dst = window 5 ∨ dst = window 6 := by
    unfold dst boxAddress target destination
    split <;> split <;> simp
  have bounds : 0x4050000 ≤ dst.toNat ∧ dst.toNat + 24 ≤ 0x4070000 := by
    rcases choice with h | h <;> rw [h] <;> decide
  have fresh : Span (fun x => ¬live x) dst 24 := by
    refine interval (by omega) ?_
    intro x lo _ h
    have := h.1
    omega
  have apart : DisjointRead sp 296 dst 24 := by
    by_cases low : sp.toNat < 0x4000000
    · exact separate (by omega) (by omega) (.inl (by omega))
    unfold dst boxAddress
    rw [ite_eq_right low]
    exact (copySpace sp).2.2
  refine ⟨?_, ⟨?_, access bounds.2, fresh⟩, ?_, apart, fun off fit => copyRead _ _ _ off 8 fit⟩
  · intro x hx
    apply ite_eq_right
    intro hit
    have outside := fresh.2 _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
    exact outside hx
  all_goals rcases choice with h | h <;> rw [h] <;> decide

end BtcLean.Impl.ISA.Spend.Malformed
