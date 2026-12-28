import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinLocks

/-!
  # The relative lock times of a block in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinForks`: if the script flags have the flag of BIP112, the function goes on only if
    the relative lock times of all transactions are over. Otherwise it returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Go.Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {flags : Script.Flags} {quick : Prop}
  [Decidable quick]
  {h : BlockHeader} {l : List BlockHeader} {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop}
  [Decidable (active 2#64 l)] {claim : (Nat → Word) → Memory → Prop} {t : CoinTable}
  {q : Nat → Word}

/-- The bit of the relative lock times. -/
theorem flag_sequence (f : Script.Flags) :
    (Spend.btcdFlagWord f).zeroExtend 64 &&& 16#64 =
      if f.checkSequenceVerify then 16#64 else 0#64 := by
  cases f
  decide +revert +kernel

set_option maxRecDepth 65536 in
/-- The function checks the relative lock times if the script flags say so. -/
theorem leads_joinForks (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (deep : D.deep + 224 ≤ depth) (deep' : G.deep + 296 ≤ depth) {rest : Nat}
    (enough : 2 * G.fee ≤ rest)
    (cheap : (3 * G.fee + 176) + ((b.txs.val.map (lockCost G D)).sum + rest) ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l)) (more : l ≠ []) (low : l.length + 65536 ≤ 2 ^ 31)
    (box : BlockBoxAt G S (u 12) b) (list : JoinTxs b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (u 12 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (known : ∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, t.Knows l.length o)
    (sequence : flags.checkSequenceVerify = true ↔ active 2#64 l)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (setup : JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length flags heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (at10 : q 10 = if quick then 1#64 else 0#64)
    (bad : ∀ q last, RuleError G D start ds₀ ks m₁ q last →
      (¬(active 2#64 l → ∀ tx ∈ b.txs.val,
        LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx))) → claim q last)
    (done : ∀ q last new hs ds k,
      (active 2#64 l → ∀ tx ∈ b.txs.val,
        LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx)) →
      rest ≤ k →
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀ ds₀ hs
        ds ks t n m₁ last → JoinKept u p last →
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length flags last →
      q 2 = u 2 + 18446744073709551384#64 → q 27 = G.thread →
      q 10 = (if quick then 1#64 else 0#64) →
      q 12 = (Spend.btcdFlagWord flags).zeroExtend 64 →
      Leads G.p G.lib ⟨0x2fc5d0#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2fc456#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  have old := state
  have saved := setup
  have saved' := kept
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same, fresh,
    dfresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  obtain ⟨data, size, word, hashes, witness⟩ := setup
  have away' := away
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [flag_sequence]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have off' : ¬flags.checkSequenceVerify = true := fun on => by simp [on] at yes
    refine done _ heap new hs ds k (fun on => absurd (sequence.mpr on) off') (by omega) old saved'
      saved ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut, *]
  · have on : flags.checkSequenceVerify = true := by
      by_contra other
      simp [other] at no
    go_run
    have whole := (pool.join others).join dpool
    go_keep whole leads_medianTime (h := l.head more) (l := l.tail) lib.rt sort jumps header
      gl.coins.types gl.tables gl.globals with v₂ heap₂ ⟨wall, ext, -⟩
    · rw [List.cons_head_tail]
      exact ⟨up, (ite_eq_right more).symm⟩
    rw [List.cons_head_tail] at ext
    go_run
    have bytes' := bytes
    go_keep whole leads_blockTransactions (b := b) merkle with v₃ heap₃ ⟨list_, count, -⟩
    replace bytes := same_all bytes' bytes
    clear bytes'
    obtain ⟨all, dpool⟩ := whole.split
    obtain ⟨pool, others⟩ := all.split
    replace same := same_all same fun s mem =>
      bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
    replace coins := coins.same lib.maps fun s mem =>
      bytes s (List.mem_append_left _ (List.mem_append_left _ mem))
    replace holds := states.same holds fun s mem => bytes s (List.mem_append_right _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (dpool.fresh start s mem).trace dfresh
    clear bytes old saved saved'
    have old : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
        (k - (3 * G.fee + 176) - 0) p bs b.txs.val hs₀ ds₀ hs ds ks t n m₁ heap₃ :=
      ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
        flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same, fresh,
        dfresh⟩
    go_run 0x444
    refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) heap₃ mid ∧
      JoinCode G.p mid ∧ JoinKept u p mid ∧
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length flags mid ∧
      JoinClock u b.txs.val.length (medianTimePast l) quick mid)
      ⟨by delta joinWrites; region, ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
        connect⟩, header⟩, flagsCode, indexes, views⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        fun last' ⟨stores, code', kept', setup', time⟩ => ?_
    case refine_19 =>
      refine leads_joinLocks (d := S.data (u 12 + 72#64)) (txs := b.txs.val) lib sort gl
        states here deep deep' enough frame args view away' link thread' chain more low box.txs
        list at_bs known
        (fun q last error no => bad q last error fun all => no (all (sequence.mp on)))
        b.txs.val.length 0 _ _ last' new hs ds (Nat.zero_add _) ?_
        (old.stores lib.maps states stores code') kept' setup' time ⟨?_, ?_, ?_, ?_, ?_⟩
        nofun fun q last new hs ds k met room state kept setup time top thread => ?_
      case refine_1 => rw [List.drop_zero]; omega
      case refine_7 =>
        have old := state
        have saved := setup
        have saved' := kept
        obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
          flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same,
          fresh, dfresh⟩ := state
        obtain ⟨data, size, word, hashes, witness⟩ := setup
        have fast := time.fast
        have still := now.world.still
        go_run 0x500
        refine done _ last new hs ds k (fun _ => met) room old saved' saved ?_ ?_ ?_ ?_
        all_goals simp only [↓readPut, *]
      all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
    all_goals simp only [readMemory]
    split <;> rfl

end BtcLean.Impl.ISA.RV64.Chain
