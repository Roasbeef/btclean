import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinFlags
import BtcLean.Impl.ISA.RV64.Chain.RuleState
import BtcLean.Impl.ISA.RV64.Chain.ScriptStates

/-!
  # The end of btcd's checkConnectBlock on RV64

  UNFINISHED: this file does not build and no module imports it from `BtcLean.lean`, because
  its addresses, frame of 248 bytes and stack slots are those of the old binary. The new
  code is at 0x2fc5c8, and the word of the script flags is ready there.

  Checked claims:
  * `leads_joinLast`: the function stores the hash of the block in the view and returns no error.
  * `leads_joinScripts`: it does so if the block is not above the last checkpoint or if all
    scripts pass. Otherwise it returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {txs : List Tx}
  {p2sh segwit run der check csv : Prop} [Decidable p2sh] [Decidable segwit] [Decidable run]
  [Decidable der] [Decidable check] [Decidable csv] {h : BlockHeader} {l : List BlockHeader}
  {active : Word → List BlockHeader → Prop} {seen : List BlockHeader → Prop}
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}

/-- The function returns no error. The view has the coins behind the block and the hash of the
block. The ranges `ks` are as they were in the memory `m`. -/
def JoinDone (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView) (start : Memory)
    (v p : Word) (bs : List Word) (txs : List Tx) (hs₀ ds₀ ks : List (Word × Nat)) (t : CoinTable)
    (hash : Hash256) (m : Memory) (q : Nat → Word) (last : Memory) : Prop :=
  q 10 = 0#64 ∧ readLE last v 8 = p ∧ Symbolic.Bytes last (v + 8#64) hash.bytes ∧
    (∀ s ∈ ks, Same s m last) ∧ (∀ s ∈ ks, Fresh G start last ks s) ∧ ∃ hs ds n,
      BlockCoins G S V last p bs txs hs t n ∧ D.holds last ds ∧
      (∀ s ∈ hs, Away s ([(v, 40)] ++ ks)) ∧ (∀ s ∈ ds, Away s ([(v, 40)] ++ hs ++ ks)) ∧
      (∀ s ∈ hs, Fresh G start last hs₀ s) ∧ ∀ s ∈ ds, Fresh G start last ds₀ s

/-- The function owns nothing in the view but the coins. -/
theorem view_away {A : Activation} {x v : Word} {rs : List (Word × Nat)} {m : Memory}
    (pool : Pool G S A (x + 18446744073709551368#64) (joinHolds x v) rs m) :
    ∀ s ∈ rs, Away s [(v, 40)] := fun s mem => List.forall_mem_singleton.mpr fun y one two => by
  have map := pool.away s mem (v, 8) (by simp [joinHolds]) y one
  have hash := pool.away s mem (v + 8#64, 32) (by simp [joinHolds]) y one
  unfold Hits at map hash two
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at map hash two
  omega

set_option maxRecDepth 65536 in
/-- The function copies the hash and returns. -/
theorem leads_joinLast (lib : CoinRuntime G V) (states : DeploymentStates G S D (u 10) seen active)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (place : Owned G.p.readable G.p.writable 8 (u 13 + 8#64, 32))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread) (chain : ChainAt G S (u 11) (h :: l))
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (done : ∀ q last, JoinDone G S V D start (u 13) p bs txs hs₀ ds₀ ks t h.hash m₁ q last →
      claim q last) :
    Leads G.p G.lib ⟨0x2fc744#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have value := node_.hash.bytes state.now.world.still
  have own_ := node_.own
  have shown_ := node_.shown
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, dpool, others, far, off, coins, holds, same, fresh, dfresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run 0x67e
  go_copy mid
  have size : h.hash.bytes.length = 32 := h.hash.2
  have key : Symbolic.Bytes mid (u 13 + 8#64) h.hash.bytes := fun i lt =>
    (copy i (by omega)).trans (value i lt)
  have stores : Changes (joinWrites (u 2) (u 13)) heap mid := by delta joinWrites; region
  delta joinWrites at stores
  have view : readLE mid (u 13) 8 = p := by simp only [readMemory]
  replace coins := coins.same lib.maps (pool.same (by region) stores)
  replace holds := states.same holds (dpool.same (by region) stores)
  replace same := same_all same (others.same (by region) stores)
  obtain ⟨now, pools⟩ := now.commit ((pool.join dpool).join others) (stores.mono (by simp))
  obtain ⟨both, others⟩ := pools.split
  obtain ⟨pool, dpool⟩ := both.split
  go_run
  go_return
  refine done _ _ ⟨by simp only [↓readPut], view, key, same, others.fresh start, hs, ds, n, coins,
    holds, fun s mem x one => (List.mem_append.mp one).elim (view_away pool s mem x) (far s mem x),
    fun s mem x one => ?_, fun s mem => (fresh s mem).last (pool.held s mem),
    fun s mem => (dfresh s mem).last (dpool.held s mem)⟩
  rw [List.append_assoc] at one
  exact (List.mem_append.mp one).elim (view_away dpool s mem x) (off s mem x)

set_option maxRecDepth 65536 in
/-- The function checks the scripts. -/
theorem leads_joinScripts [Decidable (active 4#64 l)] {deep : Nat} {price : BtcLean.Block → Nat}
    (lib : CoinRuntime G V) (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (scripts_ : ScriptStates G S V D (u 10) deep price)
    (deep₁ : D.deep ≤ depth) (deep₂ : deep ≤ depth) (cheap : D.cost + price b ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (place : Owned G.p.readable G.p.writable 8 (u 13 + 8#64, 32))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread) (chain : ChainAt G S (u 11) (h :: l))
    (caches : Shown G.p.readable 8 (u 10 + 72#64, 32)) (caches' : Within S.I (u 10 + 72#64, 32))
    (box : BlockBoxAt G S (u 12) b) (list : JoinTxs b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (u 12 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (known : ∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, (t.entry o).isSome)
    (order : segwit → p2sh) (order' : active 4#64 l → segwit)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap) {d : Word}
    (setup : JoinSetup u d b.txs.val.length p2sh segwit heap)
    (rules : JoinRules u run der check heap)
    (on : readLE heap (u 2 + 18446744073709551488#64) 8 = 3#64 ↔ csv)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (bad : ∀ q last, RuleError G D start ds₀ ks m₁ q last →
      ¬(run → t.ScriptsPass (joinFlags p2sh der check csv segwit (active 4#64 l)) b.txs.val) →
        claim q last)
    (done : ∀ q last,
      JoinDone G S V D start (u 13) p bs b.txs.val hs₀ ds₀ ks t h.hash m₁ q last →
      (run → t.ScriptsPass (joinFlags p2sh der check csv segwit (active 4#64 l)) b.txs.val) →
        claim q last) :
    Leads G.p G.lib ⟨0x2fc6c2#64, q, heap⟩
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
    go_next v last ⟨all, bytes, ⟨ds', holds, dpool, off, live⟩, error, tap⟩
    obtain ⟨pool, others⟩ := all.split
    replace same := same_all same fun s mem => bytes s (List.mem_append_right _ mem)
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (live s mem).trace dfresh
    clear bytes
    have kept' : JoinKept u p last := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have reads_ : (readLE last (u 2 + 18446744073709551420#64) 1 = if p2sh then 1#64 else 0#64) ∧
        (readLE last (u 2 + 18446744073709551421#64) 1 = if der then 1#64 else 0#64) ∧
        (readLE last (u 2 + 18446744073709551422#64) 1 = if check then 1#64 else 0#64) ∧
        (readLE last (u 2 + 18446744073709551488#64) 8 = 3#64 ↔ csv) ∧
        (readLE last (u 2 + 18446744073709551504#64) 8 = 3#64 ↔ segwit) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory, on, state_]
    go_run 0x604
    refine leads_joinFlags (p2sh := p2sh) (der := der) (check := check) (csv := csv)
      (segwit := segwit) (tap := active 4#64 l) connect frame ?_ reads_.1 reads_.2.1
      reads_.2.2.1 reads_.2.2.2.1 reads_.2.2.2.2 ?_ fun v₂ word keeps => ?_
    · assumption
    · exact tap
    have top' : v₂ 2 = u 2 + 18446744073709551368#64 := (keeps 2 (by simp)).trans (by assumption)
    have thread'' : v₂ 27 = G.thread := (keeps 27 (by simp)).trans (by assumption)
    clear keeps
    by_cases above : run
    · rw [ite_eq_left above] at run_
      go_run
      refine leads_renew now (pool.join dpool) others ?away_ (scripts_.check _ last p bs hs ds' t n
        b (joinFlags p2sh der check csv segwit (active 4#64 l))
        ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩ ?at13 ?at14
        ?box ?at_bs list known ?view ?map coins holds ?order ?order' ?at12 ?ready
        (pool.join dpool).able ?off ?apart ?args) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
      case away_ =>
        exact fun s mem => (List.mem_append.mp mem).elim (far s) fun mem x one =>
          off s mem x (List.mem_append_right _ one)
      case ready =>
        refine now.ready_pool (pool.join dpool) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
      case off => exact ((pool.join dpool).less (qs := [(u 13, 8)]) (by region)).away
      case apart => exact fun s mem x one => off s mem x (List.mem_append_left _ one)
      case map => exact kept'.map
      case order => simpa only [joinFlags, decide_eq_true_eq] using order
      case order' => simpa only [joinFlags, decide_eq_true_eq] using order'
      case after =>
        have alive := now.live
        go_next v₃ last' ⟨renew, others, bytes, verdict, hs', ds'', coins, holds, off', fresh',
          dfresh'⟩
        obtain ⟨both, far', -⟩ := renew (hs' ++ ds'') fun s mem => (List.mem_append.mp mem).elim
          (fun mem => (fresh' s mem).more fun _ => List.mem_append_left _)
          fun mem => (dfresh' s mem).more fun _ => List.mem_append_right _
        obtain ⟨pool, dpool⟩ := both.split
        replace same := same_all same bytes
        replace fresh := fun s mem => (fresh' s mem).chain fresh alive
        replace dfresh := fun s mem => (dfresh' s mem).chain dfresh alive
        have kept' : JoinKept u p last' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        by_cases pass : t.ScriptsPass (joinFlags p2sh der check csv segwit (active 4#64 l))
          b.txs.val
        · replace verdict := verdict.1 pass
          go_run 0x674
          exact leads_joinLast lib states frame place away' link thread' chain
            ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
              pool, dpool, others, fun s mem => far' s (List.mem_append_left _ mem),
              fun s mem x one => (List.mem_append.mp one).elim (off' s mem x)
                (far' s (List.mem_append_right _ mem) x), coins, holds, same, fresh, dfresh⟩ kept'
            (by assumption) (by assumption) fun q last out => done q last out fun _ => pass
        · replace verdict := verdict.2 pass
          go_run
          go_return
          exact bad _ _ ⟨by simp only [↓readPut], same, others.fresh start, ds'', holds, dfresh⟩
            fun all => pass (all above)
      all_goals (try go_side)
    · rw [ite_eq_right above] at run_
      go_run 0x674
      exact leads_joinLast lib states frame place away' link thread' chain
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
          dpool, others, far, off, coins, holds, same, fresh, dfresh⟩ kept'
        (by simp only [↓readPut]) (by simp only [↓readPut])
        fun q last out => done q last out fun yes => absurd yes above
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
