import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLook
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinCalls
import BtcLean.Impl.ISA.RV64.Chain.Model.UndoCalls
import BtcLean.Impl.ISA.RV64.Chain.StoreAnswers

/-!
  # The questions whether a block is there

  The function blockExists looks up a node in the block index and asks the database.

  Checked claims:
  * `indexLook`: `mapaccess2` on the block index meets its contract.
  * `storeAnswers`: the method `View` of the database answers that it does not have a block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `mapaccess2` on the block index returns the address of the value and says whether the value
is zero. -/
noncomputable def lookIndex (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then (findIn s).regs 10 else if k = 11 then
    if readLE s.mem ((findIn s).regs 10) 8 = 0#64 then 0#64 else 1#64
    else s.regs k, s.mem⟩

variable {serve : Word → State → State} {D : Ledger} {b f : Word}

/-- `mapaccess2` meets the contract for the lookup of a node. -/
theorem indexLook
    (look : ∀ s : State, s.regs 10 = nodesType → serve 0x1d390#64 s = lookIndex s) :
    IndexLook (program serve) indexMaps := fun S r m ms f n type map _ _ => by
  obtain ⟨shown, value⟩ := findIn_spec ⟨0x1d390#64, r, m⟩ map
  have word : readLE m ((findIn ⟨0x1d390#64, r, m⟩).regs 10) 8 = f (keyAt m (r 12) 32) :=
    value ms f n map
  refine leads_served (look _ type) .refl (Grows.refl.returned rfl rfl ⟨shown, word, ?_⟩)
  change (if readLE m ((findIn ⟨0x1d390#64, r, m⟩).regs 10) 8 = 0#64 then 0#64 else 1#64) = _
  rw [word]

/-- The method `View` of the database meets the contract for the question of blockExists. -/
theorem storeAnswers (view : serve f = viewCoins) : StoreAnswers (program serve) (ledger D) b f :=
  fun S r m y p cs c K ready able _ _ _ _ _ closure one _ _ _ held _ _ => by
    have other : readLE m (r 11) 8 ≠ 0x2de738#64 := by
      rw [closure]
      decide
    have writes : Changes [(y, 1)] m (storeLE 1 m y 0#64) :=
      changes_store .refl (fun _ => id) (.head _) _
    have own : (y, 1) ∈ [(r 2 + 8#64, 16), (y, 1)] := .tail _ (.head _)
    have grows : Grows (r 2) ([(r 2 + 8#64, 16), (y, 1)] ++ cs) 0 m (storeLE 1 m y 0#64) :=
      .stores writes (fun s one => by
        rw [List.mem_singleton.mp one]
        exact ready.able _ own) fun s one => by
        rw [List.mem_singleton.mp one]
        exact List.mem_append_left _ own
    have keep := old_fresh (old := cs) (heap := storeLE 1 m y 0#64) ready
      (fun _ => .tail _) able grows.live fun _ => id
    refine leads_served (t := ⟨r 1, fun k => if k = 10 then 0#64 else r k,
      storeLE 1 m y 0#64⟩) (by rw [view, viewCoins, ite_eq_right other, ite_eq_left closure,
        noBlock, one]) grows.frozen ((grows.le (Nat.zero_le _)).returned rfl rfl
        ⟨⟨rfl, by
          simp only [readMemory]
          rfl⟩, cs, c.count, le_rfl, keep, held⟩)

end BtcLean.Impl.ISA.RV64.Chain.Model
