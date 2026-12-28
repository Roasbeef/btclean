import BtcLean.Impl.ISA.RV64.Chain.Model.CoinCalls
import BtcLean.Impl.ISA.RV64.Chain.UndoLibrary

/-!
  # The functions that load and remove blocks in the simple program

  Checked claims:
  * `undoLibrary`: the simple functions meet all contracts for these functions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus
open Go Wide

/-- The closure of blockExists asks whether the database has a block. It does not have it. -/
def noBlock (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k,
    storeLE 1 s.mem (readLE s.mem (s.regs 11 + 8#64) 8) 0#64⟩

/-- `View` of the database. The closure that loads a block gets the address of the node, and it
returns this address plus one. The closure of blockExists gets the answer that the database does
not have the block. All other closures do nothing. -/
def viewCoins (s : State) : State :=
  if readLE s.mem (s.regs 11) 8 = 0x2e0cd0#64 then nothing s
  else if readLE s.mem (s.regs 11) 8 = 0x2ed788#64 then noBlock s
  else ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k,
    storeLE 8 s.mem (readLE s.mem (s.regs 11 + 8#64) 8) (readLE s.mem (s.regs 11 + 16#64) 8 + 1#64)⟩

/-- `Hash` returns the address of the hash. -/
def hashCoins (D : Ledger) (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then D.hashOf (s.regs 10) else s.regs k, s.mem⟩

/-- `disconnectBlock` removes the last node from the view and empties the set of changed
nodes. -/
def removeCoins (s : State) : State :=
  let v := readLE s.mem (s.regs 10 + 168#64) 8
  let d := readLE s.mem (readLE s.mem (s.regs 10 + 160#64) 8 + 56#64) 8
  let n := (readLE s.mem (v + 16#64) 8).toNat - 1
  ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k,
    renew s.mem v d n (tipNodes s.mem (readLE s.mem (s.regs 11) 8) n)⟩

variable {serve : Word → State → State} {D : Ledger} {S : Given} {b f : Word}
  {m : Memory} {cs : List (Word × Nat)} {c : CoinState} {n : Nat} {a : Word}

/-- The simple functions meet all contracts for loading and removing a block. -/
theorem undoLibrary (view : serve f = viewCoins) (hash : serve 0x2b9910#64 = hashCoins D)
    (fetch : serve 0x2f8c90#64 = nothing) (undo : serve 0x2f8268#64 = nothing)
    (redo : serve 0x2f7f60#64 = nothing) (remove : serve 0x2df5a0#64 = removeCoins) :
    UndoLibrary (program serve) indexMaps (ledger D) b f where
  load S r m x n cs c B a ready able own own' site object shown closure one two node held known
      code := by
    have other : readLE m (r 11) 8 ≠ 0x2e0cd0#64 := by
      rcases closure with eq | eq <;> rw [eq] <;> decide
    have asks : readLE m (r 11) 8 ≠ 0x2ed788#64 := by
      rcases closure with eq | eq <;> rw [eq] <;> decide
    have writes : Changes [(x, 8)] m (storeLE 8 m x (n + 1#64)) :=
      changes_store .refl (fun _ => id) (.head _) _
    have grows : Grows (r 2) ([(r 2 + 8#64, 16), (x, 8)] ++ cs) 0 m (storeLE 8 m x (n + 1#64)) :=
      .stores writes (fun s mem => ready.able s (.tail _ mem)) fun s mem => by
        rw [List.mem_singleton.mp mem]
        simp
    have keep := old_fresh (old := cs) (heap := storeLE 8 m x (n + 1#64)) ready
      (fun _ => .tail _) able grows.live fun _ => id
    refine leads_served (t := ⟨r 1, fun k => if k = 10 then 0#64 else r k,
      storeLE 8 m x (n + 1#64)⟩) ?_ grows.frozen
        ((grows.le (Nat.zero_le _)).returned rfl rfl ⟨rfl, cs, c.count, Nat.le_add_right _ _,
          keep, held.1, held.2.1, ?_⟩)
    · rw [view, viewCoins, ite_eq_right other, ite_eq_right asks]
      dsimp only
      rw [one, two]
    · rintro y B' n' (old | ⟨rfl, rfl, rfl⟩)
      · exact held.2.2 y B' n' old
      · refine ⟨held.1 _ _ known, ?_⟩
        rw [read_eight, D.hashOf_node node.1.shown.1]
        exact .of node.1.hash
  spent S r m x y z cs c B n ready able own own₁ own₂ site object shown closure one two three
      shown' held block mem code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ mem => .tail _ (.tail _ mem)) able
      (fun _ => id) fun _ => id
    refine leads_served (t := nothing ⟨f, r, m⟩) (by rw [view, viewCoins, ite_eq_left closure])
      .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl ⟨rfl, ?_⟩)
    exact same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id
  hash S r m cs c B n ready able own held block code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    have there := (held.2.2 _ _ _ block).2
    refine leads_serve hash .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨there.shown, ready.world.lasting there.own, fun x hit _ => .inl (there.own x hit),
        fun k lt => ?_, ?_⟩)
    · exact (ready.world.still _ (there.own _ (hits_offset (B.header.hash.2 ▸ lt)))).trans
        (there.value k lt)
    · exact same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id
  fetch S r m cs c B n l l' ready able own field at_ held settled block view passes code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    exact served_nothing fetch
      ⟨rfl, same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩
  undo S r m cs c B l ready able own store db held settled block spent view inputs passes
      code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    exact served_nothing undo
      ⟨rfl, same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩
  redo S r m cs c B l ready able own nil held settled block view inputs passes exist code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    exact served_nothing redo
      ⟨rfl, same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩
  remove S r m i v p d cap l ks hs cs K c B P rest ready away off able apart apart' own top site
      store lock set marks dirty free view array tip held chain settled shown block known passes
      code := by
    subst top
    have still := ready.world.still
    have index : readLE m (r 10 + 160#64) 8 = i :=
      (read_agree fun x hit => still x (site.own x ((show Part _ _ by region) x hit))).trans
        site.index
    have place : readLE m (r 10 + 168#64) 8 = v :=
      (read_agree fun x hit => still x (site.own x ((show Part _ _ by region) x hit))).trans
        site.view
    have low := view.chain.low
    have size : (readLE m (v + 16#64) 8).toNat - 1 = l.length + 1 := by
      rw [view.size, BitVec.toNat_ofNat]
      simp only [List.length_cons] at low ⊢
      omega
    obtain ⟨node, up, -⟩ := view.chain
    have parent : readLE m (r 11) 8 = S.data (r 11) :=
      read_agree fun x hit => still x (node.own x ((show Part _ _ by region) x hit))
    have length : l.length + 1 = rest.length + 1 := by
      rw [← List.length_cons, tip]
      exact height_stateAfter _
    have length' : c.chain.length = rest.length + 1 := by rw [chain, List.length_cons]
    have few : c.chain.length < c.count := held.2.1
    have room : 8 * (c.count + (B.size + P.size) + 1) ≤ Model.heap.room m := ready.room
    obtain ⟨grows, lock', free', fresh, meet, marks', view', owned⟩ := renewed ready able lock set
      marks free up (by rw [List.length_cons]; omega)
    rw [List.length_cons] at grows
    refine leads_served (t := ⟨r 1, fun k => if k = 10 then 0#64 else r k,
      renew m v d (l.length + 1) (tipNodes m (S.data (r 11)) (l.length + 1))⟩) ?_ grows.frozen
        ((grows.le (Nat.mul_le_mul_left 8 (by omega))).returned rfl rfl ⟨rfl, lock', free', _, _,
          hs, cs, c.count, Nat.le_add_right _ _, fresh, meet, apart', marks', view', owned,
          ledger_blocks held rfl (by dsimp only; omega) fun _ _ _ => id⟩)
    rw [remove, removeCoins]
    dsimp only
    rw [place, index, set, size, parent]

end BtcLean.Impl.ISA.RV64.Chain.Model
