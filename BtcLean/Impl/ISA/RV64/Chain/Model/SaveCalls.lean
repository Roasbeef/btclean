import BtcLean.Impl.ISA.RV64.Chain.Model.CoinCalls
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # The functions that save a new block in the simple program

  Checked claims:
  * `saveLibrary`: the simple functions meet the contracts for saving a block.
  * `lends`: they can use a new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Consensus
open Go Wide

variable {serve : Word → State → State} {D : Ledger} {S : Given} {b f x : Word}
  {B : BtcLean.Block}

/-- The simple functions meet the contracts for saving a block. -/
theorem saveLibrary (save : serve f = nothing) (notice : serve 0x2e9b38#64 = nothing) :
    SaveLibrary (program serve) indexMaps (ledger D) b f where
  save S r m x cs c B n ready able own site object shown closure one held block new code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => .tail _) able (fun _ => id)
      fun _ => id
    refine served_nothing save ⟨rfl, cs, c.count, Nat.le_add_right _ _, keep, fun h B' at_ => ?_,
      held.2⟩
    dsimp only at at_
    rw [Function.update_apply] at at_
    split at at_
    · next eq => exact eq ▸ Option.some.inj at_ ▸ (held.2.2 _ _ _ block).1
    · exact held.1 h B' at_
  notice S r m i v t s W c B n ready able own chain nil code site lock index held settled block
      code' := by
    have keep := old_fresh (old := s.coins) (heap := m) ready (fun _ => s.coins_sub) able
      (fun _ => id) fun _ => id
    exact served_nothing notice ⟨lock, index.lock, index.free,
      same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩

/-- The simple functions can use a new block. -/
theorem lends (known : D.stored B.header.hash = some B)
    (hash : HashIn S (D.hashOf x) B.header.hash) :
    Lends (program serve) (ledger D) S b x B := by
  rintro m cs hs bs c n held - - - - - - -
  refine ⟨held.1, held.2.1, ?_⟩
  rintro y B' n' (old | ⟨rfl, rfl, -⟩)
  · exact held.2.2 y B' n' old
  · exact ⟨known, hash⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
