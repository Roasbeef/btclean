import BtcLean.Impl.ISA.X86.Chain.InputSigOps
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.LoopRegs

/-!
# One input in `GetTransactionSigOpCost` on x86-64

The function looks up the coin of the input and adds the witness count of the
input.

Checked claims:

* `witness_site`: the arguments of the witness count.
* `costRound`: the loop returns the cost, or it goes on with the next input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeldScript InputAt ScriptAt Since StackAt costSoFar found_coin
  inputCost inputRoom inputTerm roomSoFar sumFirst_next sumFirst_room taken_part totalRoom
  witnessStacks)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {flags : Script.Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {i : Nat} {m : Memory}

/-- The arguments of the witness count of the input. -/
theorem witness_site {w : Nat → Word} {x s : Word} {heap : Memory} {F' : List (Word × Nat)}
    {spent : Nat} {lock sig : List UInt8} {witness : List (List UInt8)}
    (total : TotalSite V r flags tx utxos coins F m)
    (now : Viewing V fs r 65736 (r 6) utxos F m spent F' heap)
    (ret : readLE heap (r 4 - 96#64) 8 = x) (link : Canonical x) (df : Forward w)
    (w4 : w 4 = r 4 - 96#64) (w1 : w 1 = ((r 2).setWidth 32).setWidth 64)
    (sigAt : ScriptAt (user p) (w 7) sig heap) (small : sig.length ≤ largeLimit)
    (lockAt : HeldScript (user p) H (w 6) lock s heap)
    (offLock : Apart (r 4 - 4488#64, 4400) (w 6, 32))
    (offText : Apart (r 4 - 4488#64, 4400) (s, lock.length))
    (items : StackAt (user p) (w 2) witness heap)
    (itemSmall : (witness.getLast?.getD []).length ≤ largeLimit)
    (room : ∃ k, H.room heap (k + inputCost lock sig witness)) :
    InputSite p H w flags sig lock s witness heap := by
  have stack := total.site.stack
  have below : r 4 - 96#64 - 4392#64 = r 4 - 4488#64 := by rw [BitVec.sub_sub]; rfl
  constructor
  case link => rwa [w4, ret]
  case df => exact df
  case stack => rw [w4, below]; region
  case top => rw [w4]; region
  case taken => rw [w4, below]; exact taken_part now.mine (by region)
  case sigAt => exact sigAt
  case sigSmall => exact small
  case lockAt => exact lockAt
  case offLock => rwa [w4, below]
  case offText => rwa [w4, below]
  case items => exact items
  case itemSmall => exact itemSmall
  case mask =>
    rw [w1, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    exact total.mask
  case both => exact total.both
  case given => exact total.given
  case built => exact total.given.first now.same 1 (by decide) |>.trans total.built
  case room => exact room

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem costRound (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (total : TotalSite V r flags tx utxos coins F m)
    (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b)
    {t : State} (now : CostLoop V fs r b flags tx utxos coins F m i t) :
    Leads p lib t fun t =>
      TotalBack V r f fs utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        CostLoop V fs r b flags tx utxos coins F m (i + 1) t := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, loop, u2, u1, slot, F', now⟩ := now
  dsimp only at at_ tls loop u2 u1 slot now
  subst at_
  obtain rfl := tls.symm
  have site := total.site
  obtain ⟨coin, coinAt, lookup⟩ := found_coin site.found plain lt
  have stack := site.stack
  have few := sumFirst_room (f := inputRoom V) lt coinAt
  have record {out : Memory} (same : Frozen (user p) m out) :
      InputAt (user p) (b + BitVec.ofNat 64 (104 * i)) tx.body.inputs.val[i] out := by
    obtain ⟨-, s, first, -, -, rows⟩ := site.object.inputs
    obtain rfl : s = b := first.symm.trans start
    exact (rows.at lt).frozen same
  have ⟨⟨u4, u12, u13, u14, df⟩, u15, u5⟩ := loop
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := now.saved.code .getTransactionSigOpCost
  x_run code'
  rw [record_offset]
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] heap mid ∧
    readLE mid (r 4 - 96#64) 8 = 4645866#64 ∧ readLE mid (r 4 - 80#64) 8 = r 6)
      ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, slot⟩
  replace now := now.below host stack stores (by region) (by region)
  clear stores code' loop
  have row := record now.same
  obtain ⟨shown, fixed⟩ := row.record.user
  refine now.lookup host access (o := tx.body.inputs.val[i].prevout) (by region) (by region)
    (by region) ret (by x_side) (by x_fact) (by x_fact) (by x_fact) ?_ ?_ total.room ?_ ?_
  · simp only [↓readPut]
    exact row.point
  · simp only [↓readPut]
    exact fun x hit => row.record.fixed x (Part.head (by decide) x hit)
  · have : V.cost ≤ inputRoom V tx.body.inputs.val[i].scriptSig.code.val coin
      (tx.inputWitness i) := Nat.le_add_right _ _
    unfold roomSoFar totalRoom
    omega
  intro q g out F'' q4 kept df still copy now shown'
  replace slot : readLE out (r 4 - 80#64) 8 = r 6 := by x_fact
  have loop : LoopRegs i (costSoFar flags coins tx i) r q := by
    refine ⟨?_, by x_fact, by x_fact⟩
    constructor <;> x_fact
  have q3 : q 3 = BitVec.ofNat 64 (104 * i) := by x_fact
  clear row shown fixed kept copy still ret u12 u13 u14 u15 u5 u1 u2 u4
  rw [lookup] at shown'
  obtain ⟨⟨z, inside, part'⟩, s, held, y, mem, part⟩ := id shown'
  generalize q0 : q 0 = a at held part'
  have object : Shown (reads p) 8 (a, 48) := held.object
  have value := held.value
  have field : Part (a + 8#64, 32) (a, 48) := by region
  have away {x : Word} {k : Nat} (low : Part (x, k) (r 4 - 65736#64, 65736)) :
      Apart (x, k) (a + 8#64, 32) ∧
        Apart (x, k) (s, coin.output.scriptPubKey.code.val.length) :=
    ⟨((now.away z inside).mono_right low).symm.mono_right (field.trans part'), ((now.away y
      mem).mono_right low).symm.mono_right part⟩
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  obtain ⟨headerShown, headerFixed⟩ := site.object.inputs.header.user
  have ⟨⟨u4, u12, u13, u14, _⟩, u15, u5⟩ := loop
  have code' := now.saved.code .getTransactionSigOpCost
  x_run code'
  refine leads_branch (fun yes => absurd yes held.unspent) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] out mid ∧
    readLE mid (r 4 - 96#64) 8 = 4645899#64 ∧ readLE mid (r 4 - 80#64) 8 = r 6)
      ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, slot⟩
  have low : Part (r 4 - 96#64, 8) (r 4 - 65736#64, 65736) := by region
  have script := held.script.after (Since.changes (H := H) stores
    (by simpa using taken_part now.mine low)) (by simpa using (away low).1)
      (by simpa using (away low).2)
  replace now := now.below host stack stores low (by region)
  clear stores low code' value held shown' begin_
  have room := sumFirst_next (f := inputRoom V) lt coinAt
  have cost := sumFirst_next (f := inputTerm flags) lt coinAt
  have unit : inputRoom V tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) =
    V.cost + inputCost coin.output.scriptPubKey.code.val tx.body.inputs.val[i].scriptSig.code.val
      (tx.inputWitness i) := rfl
  have limit : inputTerm flags tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) <
      2 ^ 32 :=
    ((Nat.le_add_left _ _).trans (sumFirst_room (f := inputTerm flags) lt coinAt)).trans_lt
      (show _ < 2 ^ 32 from total.witness)
  have lt' : i < (witnessStacks tx).length := by
    rw [witnessStacks, List.length_map, List.length_range]
    exact lt
  have stackAt := (site.object.frozen now.same).witness.at lt'
  rw [(site.object.inputs.header.first now.same 8 (by decide)).trans start] at stackAt
  have itemSmall := total.items _ (List.getElem_mem lt')
  rw [show (witnessStacks tx)[i] = tx.inputWitness i by simp [witnessStacks]] at stackAt itemSmall
  have row := record now.same
  have low : Part (r 4 - 4488#64, 4392) (r 4 - 65736#64, 65736) := by region
  have wide : Part (r 4 - 4488#64, 4400) (r 4 - 65736#64, 65736) := by region
  refine leads_handed (leads_countWitnessSigOps (flags := flags) (s := s)
    (lock := coin.output.scriptPubKey.code.val)
    (sig := tx.body.inputs.val[i].scriptSig.code.val) (witness := tx.inputWitness i)
    host now.saved.code now.saved.callees cover
    (witness_site total now ret (by x_side) (by x_fact) (by x_fact) (by x_fact) ?_
      (site.small _ (List.getElem_mem lt)) ?_ ?_ (away wide).2 ?_ itemSmall
      ((now.room total.room (by unfold roomSoFar totalRoom; omega)).imp fun _ => V.room_heap)))
        keep ?_
  · simp only [↓readPut]
    rw [← BitVec.add_assoc]
    exact row.script
  · simp only [↓readPut]
    exact script
  · simp only [↓readPut]
    exact (away wide).1
  · simp only [↓readPut]
    rw [BitVec.add_comm (BitVec.ofNat 64 (104 * i)), ← BitVec.add_assoc]
    exact stackAt
  rintro w g last w4 kept df - ⟨step, value⟩ same
  simp only [↓readPut] at step w4 ⊢
  rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega] at step ⊢
  rw [show r 4 - 96#64 - 4392#64 = r 4 - 4488#64 by rw [BitVec.sub_sub]; rfl] at step
  rw [ret]
  replace value := value.trans (congrArg _ (Nat.mod_eq_of_lt limit))
  have local_ : Part (r 4 - 80#64, 8) (r 4 - 65736#64, 65736) := by region
  have copy : Copy mid last (r 4 - 80#64) (r 4 - 80#64) 8 :=
    now.toWatching.copy step.plain local_ (by simpa using by region)
  replace slot : readLE last (r 4 - 80#64) 8 = r 6 := by x_fact
  replace now := now.beside host step same (by simpa using ⟨low, by region⟩)
  refine costNext host total plain lt start (n := inputTerm flags _ coin _) ?_ value ?_ slot
    (now.less (k := roomSoFar V coins tx (i + 1)) (by unfold roomSoFar; omega))
  · refine ⟨?_, by x_fact, by x_fact⟩
    constructor <;> x_fact
  · rw [costSoFar, costSoFar, cost, Nat.add_assoc]

end BtcLean.Impl.ISA.X86.Chain
