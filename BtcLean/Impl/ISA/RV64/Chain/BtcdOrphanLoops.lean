import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanAppend
import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanFound
import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup
import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanPop
import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanTake

/-!
  # btcd's processOrphans runs its two loops

  The outer loop takes a hash from the array. The inner loop accepts the blocks that wait for that
  hash and appends their hashes. Each accepted block leaves one block fewer that waits, and adds one
  hash. So twice the number of waiting blocks plus the length of the array goes down in each turn.

  Checked claims:
  * `leads_orphanLoops`: from the head of either loop, the function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {d g w : Word} {Z : SetView} {times : Nat → Prop} {u : Nat → Word}

/-- From the head of either loop, the function returns. -/
theorem leads_orphanLoops (fixed : OrphanFixed G V C O E d g w Z times u) (n : Nat) :
    orphanHead G V C O E u n ∧ orphanBody G V C O E u n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have head : orphanHead G V C O E u n := by
      intro S H A s t W c f T ms os k P es count nodes e p cap Ks q m h le at_ thread self ptr len
        room
      refine leads_orphanPop fixed h at_ self ptr len room
        fun H' q' heap p' a K Ks' split h' two thread' self' ptr' len' room' zero hash text slot =>
          ?_
      subst split
      rw [List.length_cons] at le
      exact (ih (2 * es.length + Ks'.length) (by omega)).2 S H' A s t W c f T ms os k P es count
        nodes e p' (cap - 1) Ks' K a q' heap h' (Nat.le_refl _) two thread' self' ptr' len' room'
        zero hash text slot
    refine ⟨head, ?_⟩
    intro S H A s t W c f T ms os k P es count nodes e p cap Ks K a q m h le at_ thread self ptr len
      room index hash text slot
    refine leads_orphanLookup fixed h at_ thread self ptr len room index hash text slot ?_
      fun H₁ e₁ q₁ m₁ h₁ two₁ thread₁ zero₁ len₁ room₁ index₁ ptr₁ slot₁ waits => ?_
    · rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact (ih _ lt).1
      · rw [eq]
        exact head
    refine leads_orphanFound fixed h₁ two₁ thread₁ len₁ room₁ index₁ ptr₁ slot₁ text waits
      fun H₂ e₂ q₂ m₂ o op h₂ member parent pooled two₂ thread₂ len₂ room₂ index₂ ptr₂ slot₂
        orphan block shown mine new => ?_
    refine leads_orphanTake fixed h₂ member parent pooled two₂ len₂ room₂ index₂ ptr₂ slot₂ orphan
      block shown mine new
      fun S' H₃ s' t' W' c' f' T' ms' os' k' P' es' count' nodes' e₃ q₃ m₃ h₃ size more spare two₃
        thread₃ len₃ room₃ index₃ ptr₃ slot₃ added => ?_
    refine leads_orphanAppend fixed h₃ spare two₃ len₃ room₃ index₃ ptr₃ slot₃ added
      (more.text new) fun H₄ A' e₄ q₄ m₄ p' cap' h₄ two₄ thread₄ self₄ ptr₄ len₄ room₄ index₄ hash₄
        slot₄ => ?_
    have small : 2 * es'.length + (Ks ++ [o.block.header.hash]).length < n := by
      rw [List.length_append, List.length_singleton]
      omega
    refine (ih _ small).2 S' H₄ A' s' t' W' c' f' T' ms' os' k' P' es' count' nodes' e₄ p' cap'
      (Ks ++ [o.block.header.hash]) K a q₄ m₄ h₄ (Nat.le_refl _) two₄ thread₄ self₄ ptr₄ ?_ room₄
      index₄ hash₄ (more.text text) slot₄
    rw [List.length_append]
    exact len₄

end BtcLean.Impl.ISA.RV64.Chain
