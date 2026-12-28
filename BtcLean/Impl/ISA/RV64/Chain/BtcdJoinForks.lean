import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinLocks

/-!
  # The relative lock times of a block in btcd's checkConnectBlock on RV64

  UNFINISHED: this file does not build and no module imports it from `BtcLean.lean`, because
  its addresses, frame of 248 bytes and stack slots are those of the old binary. The new
  code is at 0x2fc456, and it reads the flag for the lock times from the word of the script flags.

  Checked claims:
  * `leads_joinForks`: if BIP68 is active, the function goes on only if the relative lock times of
    all transactions are over. Otherwise it returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {p2sh segwit run der check : Prop}
  [Decidable p2sh] [Decidable segwit] [Decidable run] [Decidable der] [Decidable check]
  {h : BlockHeader} {l : List BlockHeader} {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop}
  [Decidable (active 2#64 l)] {claim : (Nat → Word) → Memory → Prop} {t : CoinTable}
  {q : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function asks for the state of the deployment. -/
theorem leads_joinForks (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (deep : D.deep + 224 ≤ depth) (deep' : G.deep + 296 ≤ depth) {rest : Nat}
    (enough : 2 * G.fee ≤ rest)
    (cheap : D.cost + (3 * G.fee + 176) + ((b.txs.val.map (lockCost G D)).sum + rest) ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l)) (more : l ≠ []) (low : l.length + 65536 ≤ 2 ^ 31)
    (box : BlockBoxAt G S (u 12) b) (list : JoinTxs b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (u 12 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (known : ∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, t.Knows l.length o)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (setup : JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length p2sh segwit heap)
    (rules : JoinRules u run der check heap)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread) (at10 : q 10 = u 10)
    (at14 : q 14 = u 11)
    (bad : ∀ q last, RuleError G D start ds₀ ks m₁ q last →
      (¬(active 2#64 l → ∀ tx ∈ b.txs.val,
        LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx))) → claim q last)
    (done : ∀ q last new hs ds k,
      (active 2#64 l → ∀ tx ∈ b.txs.val,
        LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx)) →
      rest ≤ k →
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀ ds₀ hs
        ds ks t n m₁ last → JoinKept u p last →
      JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length p2sh segwit last →
      JoinRules u run der check last →
      (readLE last (u 2 + 18446744073709551488#64) 8 = 3#64 ↔ active 2#64 l) →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread →
      Leads G.p G.lib ⟨0x2fc6c2#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2fc53a#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, dpool, others, far, off, coins, holds, same, fresh, dfresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  obtain ⟨data, size, hashes, witness, state_⟩ := setup
  obtain ⟨run_, der_, check_⟩ := rules
  have away' := away
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run
  refine leads_askDeployment (ds := ds) (ks := hs ++ ks) (hl := l) states now dpool
    (pool.join others) off holds ?_ ?_ here ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next v last ⟨all, bytes, ⟨ds', holds, dpool, off, live⟩, error, on⟩
    obtain ⟨pool, others⟩ := all.split
    replace same := same_all same fun s mem => bytes s (List.mem_append_right _ mem)
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (live s mem).trace dfresh
    clear bytes
    have old : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new (k - D.cost) p bs
        b.txs.val hs₀ ds₀ hs ds' ks t n m₁ last :=
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
        dpool, others, far, off, coins, holds, same, fresh, dfresh⟩
    go_run
    refine leads_branch (fun yes => ?_) fun no => ?_
    · go_run
      have whole := all.join dpool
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
      clear bytes old
      have old : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
          (k - D.cost - (3 * G.fee + 176) - 0) p bs b.txs.val hs₀ ds₀ hs ds' ks t n m₁ heap₃ :=
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
          dpool, others, far, off, coins, holds, same, fresh, dfresh⟩
      go_run 0x53e
      refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) heap₃ mid ∧
        SequenceCode G.p mid ∧ JoinKept u p mid ∧
        JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length p2sh segwit mid ∧
        JoinRules u run der check mid ∧ JoinClock u b.txs.val.length (medianTimePast l) mid)
        ⟨by delta joinWrites; region, ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
          connect⟩, header⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
          fun last' ⟨stores, code', kept', setup', flags, time⟩ => ?_
      case refine_22 =>
        refine leads_joinLocks (d := S.data (u 12 + 72#64)) (txs := b.txs.val) lib sort gl
          states here deep deep' enough frame args view away' link thread' chain more low box.txs
          list at_bs known
          (fun q last error no => bad q last error fun all => no (all (on.mp yes)))
          b.txs.val.length 0 _ _ last' new hs ds' (Nat.zero_add _) ?_
          (old.stores lib.maps states stores code') kept' setup' flags time ⟨?_, ?_, ?_, ?_, ?_⟩
          nofun fun q last new hs ds k met room state kept setup rules time => done q last new hs ds
            k (fun _ => met) room state kept setup rules
            ⟨fun _ => on.mp yes, fun _ => time.state⟩
        case refine_1 => rw [List.drop_zero]; omega
        all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
      all_goals simp only [readMemory, state_, yes]
    · refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) last mid ∧
        SequenceCode G.p mid ∧ JoinKept u p mid ∧
        JoinSetup u (S.data (u 12 + 72#64)) b.txs.val.length p2sh segwit mid ∧
        JoinRules u run der check mid ∧
        (readLE mid (u 2 + 18446744073709551488#64) 8 = 3#64 ↔ active 2#64 l))
        ⟨by delta joinWrites; region, ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
          connect⟩, header⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩, ?_⟩ fun last' ⟨stores, code', kept', setup', flags, on'⟩ => ?_
      case refine_19 =>
        exact done _ last' new hs ds' _ (fun yes => absurd (on.mpr yes) no) (by omega)
          (old.stores lib.maps states stores code') kept' setup' flags on'
          (by simp only [↓readPut]) (by simp only [↓readPut])
      all_goals simp only [readMemory, state_, on]
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
