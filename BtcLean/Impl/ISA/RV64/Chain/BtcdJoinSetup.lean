import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectArgs
import BtcLean.Impl.ISA.RV64.Chain.BtcdScriptFlags
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.RuleState

/-!
  # The preparation for the loops of btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinSetup`: the function gets the rules for the scripts and the transactions of the
    block, and it arrives at the loop over the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams}
  {last : Option Nat} {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop} [Decidable (active 2#64 l)] [Decidable (active 3#64 l)]
  [Decidable (active 4#64 l)] {claim : (Nat → Word) → Memory → Prop} {t : CoinTable}
  {q : Nat → Word}

/-- The registers at the head of the loop over the transactions. -/
structure JoinLoopRegs (G : Program) (u : Nat → Word) (d : Word) (len j sum fees : Nat)
    (flags : Flags) (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551384#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of the next transaction. -/
  index : q 8 = BitVec.ofNat 64 j
  /-- The sum of the signature operation costs. -/
  total : q 9 = BitVec.ofNat 64 sum
  /-- The sum of the fees. -/
  paid : q 7 = BitVec.ofNat 64 fees
  /-- The array. -/
  data : q 6 = d
  /-- The place of the next pointer. -/
  place : q 10 = d + BitVec.ofNat 64 (8 * j)
  /-- The number of transactions. -/
  size : q 11 = BitVec.ofNat 64 len
  /-- The flag for script hashes. -/
  hashes : q 13 = if flags.p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : q 14 = if flags.witness then 1#64 else 0#64

/-- The function reads the flag for script hashes from the word. -/
theorem flag_p2sh (f : Flags) :
    (if 0 < ((Spend.btcdFlagWord f).setWidth 64 &&& 1#64).toNat then 1#64 else 0#64 : Word) =
      if f.p2sh then 1#64 else 0#64 := by
  cases f
  decide +revert +kernel

/-- The function reads the flag for witnesses from the word. -/
theorem flag_witness (f : Flags) :
    (if 0 < ((Spend.btcdFlagWord f).setWidth 64 &&& 4096#64).toNat then 1#64 else 0#64 : Word) =
      if f.witness then 1#64 else 0#64 := by
  cases f
  decide +revert +kernel

/-- A word of four bytes keeps the flags. -/
theorem flag_word (w : BitVec 32) :
    ((w.setWidth 64 >>> 0).setWidth 32).setWidth 64 = w.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
  have := w.isLt
  omega

set_option maxRecDepth 65536 in
/-- The function gets the rules for the scripts and the transactions of the block. -/
theorem leads_joinSetup (lib : CoinRuntime G V)
    (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (site : BtcdConnectArgs G S u l b P last bs)
    (deep : D.deep + 40 ≤ depth) (deep' : G.deep + 88 ≤ depth) (cheap : 3 * D.cost ≤ k)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (done : ∀ q last hs ds,
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new (k - 3 * D.cost) p bs
        b.txs.val hs₀ ds₀ hs ds ks t n m₁ last → JoinKept u p last →
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length
        (blockFlags P (ScriptHashOn b.header) active b.header l) last →
      JoinLoopRegs G u (S.data (u 12 + 72#64)) b.txs.val.length 0 0 0
        (blockFlags P (ScriptHashOn b.header) active b.header l) q →
      Leads G.p G.lib ⟨0x2fc2a4#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2fc1a8#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  have frame := site.frame
  have args := site.args
  have away := site.away
  have box := site.box
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same,
    fresh, dfresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have alive := now.live
  go_run
  refine leads_renew now dpool (pool.join others) off
    (leads_btcdScriptFlags (D := D) (h := b.header) (l := l) (P := P) (known := seen)
      (active := active) ?code states here ?node ?field ?field' ?rules ?clock ?ready dpool.able
      ?spill holds) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
  case after =>
    go_next v last ⟨renew, others, same', word, noErr, -, ds', holds, fresh'⟩
    obtain ⟨dpool, off, live⟩ := renew ds' fresh'
    replace same := same_all same fun s mem => same' s (List.mem_append_right _ mem)
    replace coins := coins.same lib.maps fun s mem => same' s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (fresh' s mem).chain dfresh alive
    clear same' fresh' renew
    go_run
    have whole := others.join dpool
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
        (k - 3 * D.cost - 0) p bs b.txs.val hs₀ ds₀ hs ds' ks t n m₁ heap₂ :=
      ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
        flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same,
        fresh, dfresh⟩
    go_run 0x1d4
    simp only [flag_p2sh, flag_witness] at jumps reads sigs scripts merkle sizes sanity code
    simp only [flag_p2sh, flag_witness] at connect header flagsCode indexes views ⊢
    refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) heap₂ mid ∧
      JoinCode G.p mid ∧ JoinKept u p mid ∧ JoinSetup u (S.data (u 12 + 72#64))
        b.txs.val.length (blockFlags P (ScriptHashOn b.header) active b.header l) mid)
      ⟨by delta joinWrites; region, ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
        connect⟩, header⟩, flagsCode, indexes, views⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        fun last' ⟨stores, code', kept', setup'⟩ => ?_
    case refine_15 =>
      refine done _ last' hs ds' (old.stores lib.maps states stores code') kept' setup'
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
    all_goals simp only [readMemory]
    · exact flag_word _
    all_goals split <;> rfl
  case node => exact site.chain
  case field => exact site.field
  case field' => exact site.field'
  case rules => exact site.rules
  case clock => exact site.clock
  case ready =>
    refine now.ready_pool (qs := []) dpool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
