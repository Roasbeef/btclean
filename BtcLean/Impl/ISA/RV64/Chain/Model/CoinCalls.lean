import BtcLean.Impl.ISA.RV64.Chain.Model.Ledger
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.ViewCalls

/-!
  # The functions for the coins in the simple program

  Checked claims:
  * `coinLibrary`: the simple functions meet all contracts for the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus
open Go Wide

open Classical in
/-- `checkConnectBlock` looks up the verdict for the block. -/
noncomputable def checkCoins (D : Ledger) (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then
    if ∃ B, D.stored (hashAt s.mem (D.hashOf (s.regs 12))) = some B ∧ D.right B then 0#64
    else ruleErrorTable else s.regs k, s.mem⟩

/-- `countSpentOutputs` counts the inputs of the stored block. -/
def countCoins (D : Ledger) (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then
    ((D.stored (hashAt s.mem (D.hashOf (s.regs 10)))).elim 0#64 fun B =>
      BitVec.ofNat 64 (spendCount B)) else s.regs k, s.mem⟩

/-- `connectBlock` appends the node at X11 to the view and empties the set of changed
nodes. -/
def connectCoins (s : State) : State :=
  let v := readLE s.mem (s.regs 10 + 168#64) 8
  let d := readLE s.mem (readLE s.mem (s.regs 10 + 160#64) 8 + 56#64) 8
  let n := (readLE s.mem (v + 16#64) 8).toNat
  ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k,
    renew s.mem v d (n + 1) (tipNodes s.mem (s.regs 11) (n + 1))⟩

variable {serve : Word → State → State} {D : Ledger} {S : Given} {b : Word}
  {m : Memory} {cs : List (Word × Nat)} {c : CoinState} {n : Nat}

/-- A function that only returns nil. -/
theorem served_nothing {pc : Word} {r : Nat → Word} {rs : List (Word × Nat)} {cost : Nat}
    {out : (Nat → Word) → Memory → Prop} (at_ : serve pc = nothing)
    (ok : out (fun k => if k = 10 then 0#64 else r k) m) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ rs cost out) :=
  leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl ok)

/-- The coins are the same behind a function that changes no coins. -/
theorem same_coins {heap : Memory} (held : (ledger D).holds S m b cs c) (live : ∀ s ∈ cs,
    Fresh (program serve) m heap cs s) {c' : CoinState} (stored : c'.stored = c.stored)
    (few : c'.chain.length ≤ c.chain.length) (more : c.count ≤ n)
    (blocks : ∀ x B n, c'.blocks x B n → c.blocks x B n) :
    Coins (program serve) (ledger D) S b cs n m heap c' :=
  ⟨cs, c.count, more, live, ledger_blocks held stored (lt_of_le_of_lt few held.2.1) blocks⟩

/-- The ranges of the caller are still in use. -/
theorem old_fresh {r : Nat → Word} {rs l old : List (Word × Nat)} {depth cost : Nat}
    {heap : Memory} (ready : Ready (program serve) S r m rs l depth cost)
    (sub : ∀ s ∈ cs, s ∈ l) (able : ∀ s ∈ cs, Able (program serve) S s)
    (live : ∀ x, Model.heap.live m x → Model.heap.live heap x) (own : ∀ s ∈ cs, s ∈ old) :
    ∀ s ∈ cs, Fresh (program serve) m heap old s := fun s mem x hit => by
  have used := ready.shown s (sub s mem) x hit
  exact ⟨(able s mem x hit).1, used.user, live x used.live, fun _ => ⟨s, own s mem, hit⟩⟩

/-- The simple functions meet all contracts for the coins. -/
theorem coinLibrary (library : IndexLibrary (program serve) indexMaps)
    (check : serve 0x2f6538#64 = checkCoins D) (count : serve 0x2dd748#64 = countCoins D)
    (store : serve 0x2f0a58#64 = nothing) (connect : serve 0x2dcaf8#64 = connectCoins) :
    CoinLibrary (program serve) indexMaps (ledger D) b where
  mono _ _ le := by
    change 8 * (_ + 1) ≤ 8 * (_ + 1)
    omega
  same held _ := held
  more held _ := held
  extend held e := ⟨held.1, held.2.1, fun x B n one =>
    ⟨(held.2.2 x B n one).1, (held.2.2 x B n one).2.extend e⟩⟩
  forget held chain stored blocks _ _ _ count :=
    ledger_blocks held stored (by rw [chain, count]; exact held.2.1) blocks
  empty_same _ _ := trivial
  view held _ _ _ _ _ _ _ _ := held
  small S r m ready := by
    refine (library.small S r m ready).mono fun _ back => ?_
    exact back.imp fun _ _ _ => ⟨[], by simp, trivial⟩
  check S r m cs c B l ready able own top node held settled block view nil passes start code := by
    obtain ⟨known, hash⟩ := held.2.2 _ _ _ block
    have look := hash.at_ ready.world.still
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    refine leads_serve check .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl ?_)
    refine ⟨?_, fun _ => same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id,
      fun _ => same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩
    dsimp only [checkCoins]
    rw [ite_eq_left rfl, look, known]
    refine ⟨fun yes => ite_eq_left ⟨B, rfl, yes⟩, fun no => ite_eq_right ?_⟩
    rintro ⟨B', same, yes⟩
    obtain rfl := Option.some.inj same
    exact no yes
  count S r m cs c B n ready able own held block some code := by
    obtain ⟨known, hash⟩ := held.2.2 _ _ _ block
    have look := hash.at_ ready.world.still
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    refine leads_serve count .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨?_, same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩)
    dsimp only [countCoins]
    rw [ite_eq_left rfl, look, known]
    rfl
  store S r m cs c B cap ready able own field at_ held settled block _ passes slice none room mem
      owned size code := by
    have keep := old_fresh (old := cs) (heap := m) ready (fun _ => id) able (fun _ => id)
      fun _ => id
    refine served_nothing store ?_
    exact ⟨fun _ => ⟨rfl, same_coins held keep rfl le_rfl (Nat.le_add_right _ _) fun _ _ _ => id⟩,
      fun no => absurd trivial no⟩
  connect S r m i v p t d cap l ks hs cs K c B ready away off able apart apart' own top site lock
      set marks dirty free view array tip node held ahead block spent passes exist code := by
    subst top
    have still := ready.world.still
    have index : readLE m (r 10 + 160#64) 8 = i :=
      (read_agree fun x hit => still x (site.own x ((show Part _ _ by region) x hit))).trans
        site.index
    have place : readLE m (r 10 + 168#64) 8 = v :=
      (read_agree fun x hit => still x (site.own x ((show Part _ _ by region) x hit))).trans
        site.view
    have low := view.chain.low
    have size : (readLE m (v + 16#64) 8).toNat = l.length := by
      rw [view.size, BitVec.toNat_ofNat]
      omega
    have length : l.length = c.chain.length + 1 := by rw [tip]; exact height_stateAfter _
    have more : c.count + 1 ≤ c.count + B.size := by
      rw [block_size]
      omega
    have few : c.chain.length < c.count := held.2.1
    have room : 8 * (c.count + B.size + 1) ≤ Model.heap.room m := ready.room
    obtain ⟨grows, lock', free', fresh, meet, marks', view', owned⟩ := renewed ready able lock set
      marks free node (by rw [List.length_cons]; omega)
    rw [List.length_cons] at grows
    refine leads_served (t := ⟨r 1, fun k => if k = 10 then 0#64 else r k,
      renew m v d (l.length + 1) (tipNodes m (r 11) (l.length + 1))⟩) ?_ grows.frozen
        ((grows.le (Nat.mul_le_mul_left 8 (by omega))).returned rfl rfl ⟨rfl, lock', free', _, _,
          hs, cs, c.count + 1, more, fresh, meet, apart', marks', view', owned,
          ledger_blocks held rfl (Nat.succ_lt_succ held.2.1) fun _ _ _ => id⟩)
    rw [connect, connectCoins]
    dsimp only
    rw [place, index, set, size]

end BtcLean.Impl.ISA.RV64.Chain.Model
