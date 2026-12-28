import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectArgs
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinCosts
import BtcLean.Impl.ISA.RV64.Chain.RuleState

/-!
  # The preparation for the loops of btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinSetup`: the function compares the time of the block with the first time of BIP16,
    and it asks for the state of the deployment for witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams}
  {last : Option Nat} {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop} [Decidable (active 3#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}

/-- The function stores whether the block comes before the first time of BIP16. -/
theorem clock_flag {time : Nat} (low : time < 2 ^ 32) {on : Prop} [Decidable on]
    (on_ : on ↔ scriptHashTime ≤ time) :
    (if (BitVec.ofNat 64 time).toInt < 1333238400 then 1#64 else 0#64) =
      if on then 0#64 else 1#64 := by
  rw [toInt_small (by omega)]
  rw [scriptHashTime] at on_
  by_cases yes : on
  · have := on_.mp yes
    rw [ite_eq_left yes, ite_eq_right (by omega)]
  · have := on_.not.mp yes
    rw [ite_eq_right yes, ite_eq_left (by omega)]

/-- The function stores the last byte of a state as a word. -/
theorem state_byte (w : Word) : (w.setWidth 8).setWidth 64 = w &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

/-- The function compares a word with three by a subtraction. -/
theorem state_three (w : Word) :
    (if BitVec.toNat (w + 18446744073709551613#64) < 1 then 1#64 else 0#64) =
      if w = 3#64 then 1#64 else 0#64 := by
  refine if_congr ?_ rfl rfl
  rw [Nat.lt_one_iff, ← BitVec.toNat_inj, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The function turns a flag of one byte around. -/
theorem flag_not {on : Prop} [Decidable on] :
    (if BitVec.toNat (((if on then 0#64 else 1#64 : Word).setWidth 8).setWidth 64) < 1 then 1#64
      else 0#64) = if on then 1#64 else 0#64 := by
  by_cases yes : on <;> simp [yes]

/-- The rules of BIP16 count for the block. -/
abbrev ScriptHashOn (h : BlockHeader) : Prop := scriptHashTime ≤ h.time.toNat

set_option maxRecDepth 65536 in
/-- The function finds the transactions and the first two rules. -/
theorem leads_joinSetup {on : Prop} [Decidable on] (on_ : on ↔ ScriptHashOn b.header)
    (lib : CoinRuntime G V)
    (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (site : BtcdConnectArgs G S u l b P last bs)
    (deep : D.deep ≤ depth) (deep' : G.deep + 88 ≤ depth) (cheap : D.cost ≤ k)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (done : ∀ q last hs ds,
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new (k - D.cost) p bs b.txs.val
        hs₀ ds₀ hs ds ks t n m₁ last → JoinKept u p last →
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length on (active 3#64 l) last →
      JoinCostRegs G u (S.data (u 12 + 72#64)) b.txs.val.length 0 0 on (active 3#64 l) q →
      Leads G.p G.lib ⟨0x2fc2f2#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2fc1a8#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id site.chain
  have own_ := node_.own
  have shown_ := node_.shown
  have time := node_.time
  have few := b.header.time.toNat_lt
  have frame := site.frame
  have args := site.args
  have away := site.away
  have clock_ := site.clock.shown
  have clockOwn := site.clock.own
  have wall := site.clock.wall
  have ext := site.clock.seconds
  have box := site.box
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, dpool, others, far, off, coins, holds, same, fresh, dfresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run
  simp only [clock_flag few on_] at jumps reads sigs scripts merkle sizes sanity code
  simp only [clock_flag few on_] at connect header ⊢
  clear wall ext clock_ clockOwn few time
  refine leads_askDeployment (ds := ds) (ks := hs ++ ks) (hl := l) states now dpool
    (pool.join others) off holds ?_ ?_ here ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next v last ⟨all, bytes, ⟨ds', holds, dpool, off, live⟩, error, seg⟩
    obtain ⟨pool, others⟩ := all.split
    replace same := same_all same fun s mem => bytes s (List.mem_append_right _ mem)
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (live s mem).trace dfresh
    clear bytes
    go_run
    have whole := all.join dpool
    go_keep whole leads_blockTransactions (b := b) merkle with v₂ heap₂ ⟨list_, count, -⟩
    obtain ⟨all, dpool⟩ := whole.split
    obtain ⟨pool, others⟩ := all.split
    replace same := same_all same fun s mem =>
      bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
    replace coins := coins.same lib.maps fun s mem =>
      bytes s (List.mem_append_left _ (List.mem_append_left _ mem))
    replace holds := states.same holds fun s mem => bytes s (List.mem_append_right _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (dpool.fresh start s mem).trace dfresh
    clear bytes
    have old : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
        (k - D.cost - 0) p bs b.txs.val hs₀ ds₀ hs ds' ks t n m₁ heap₂ :=
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
        dpool, others, far, off, coins, holds, same, fresh, dfresh⟩
    go_run 0x222
    have flag₂ := flag_not (on := on)
    have three : (if BitVec.toNat (((v 10).setWidth 8).setWidth 64 + 18446744073709551613#64) < 1
        then 1#64 else 0#64) = if active 3#64 l then 1#64 else 0#64 := by
      rw [state_byte, state_three]
      exact if_congr seg rfl rfl
    simp only [flag₂, three] at jumps reads sigs scripts merkle sizes sanity code
    simp only [flag₂, three] at connect header ⊢
    clear flag₂ three
    rw [← state_byte] at seg
    generalize ((v 10).setWidth 8).setWidth 64 = w at *
    refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) heap₂ mid ∧
      SequenceCode G.p mid ∧ JoinKept u p mid ∧
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length on (active 3#64 l) mid)
      ⟨by delta joinWrites; region, ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
        connect⟩, header⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        fun last' ⟨stores, code', kept', setup'⟩ => ?_
    case refine_15 =>
      refine done _ last' hs ds' (old.stores lib.maps states stores code') kept' setup'
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
    case refine_12 | refine_13 => simp only [readMemory]; split <;> rfl
    all_goals simp only [readMemory, seg]
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
