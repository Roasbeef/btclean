import BtcLean.Impl.ISA.RV64.Chain.BtcdHashMissing
import BtcLean.Impl.ISA.RV64.Chain.BtcdPrecise
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark

/-!
  # One input in btcd's CountP2SHSigOps on RV64

  Checked claims:
  * `leads_hashCheck`: the function adds the count for one coin, or it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i len j sum : Nat} {p a y z : Word}
  {bs : List Word} {txs : List Tx} {tx : Tx} {t : CoinTable}
  {claim : (Nat → Word) → Memory → Prop} {input : SegwitInput} {q : Nat → Word} {heap : Memory}

/-- What the loop keeps in the frame: the number of inputs, the index of this input, the sum of
the counts before, the place of the pointer to the input, and this pointer. -/
structure HashLoopSaved (x : Word) (len j sum : Nat) (z y : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The index. -/
  index : readLE m (x + 18446744073709551480#64) 8 = BitVec.ofNat 64 j
  /-- The sum. -/
  total : readLE m (x + 18446744073709551488#64) 8 = BitVec.ofNat 64 sum
  /-- The place of the pointer. -/
  place : readLE m (x + 18446744073709551608#64) 8 = z
  /-- The pointer. -/
  point : readLE m (x + 18446744073709551504#64) 8 = y

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. The inputs before have the count
`sum`. -/
theorem leads_hashCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 392 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551376#64, 240))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (away : Separate (costWrites (u 2) 24) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread)
    (state : CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (saved : HashLoopSaved (u 2) len j sum z y heap)
    (at_y : InputAt G S y input) (short : input.input.scriptSig.code.val.length < 2 ^ 31)
    (fits : ∀ c, coinOf (t.entry input.input.prevout) = some c →
      sum + inputPayToScriptHashSigOps input.input.scriptSig.code.val c < 2 ^ 63)
    (top : q 2 = u 2 + 18446744073709551376#64) (thread : q 27 = G.thread)
    (slot : Shown G.p.readable 8 (q 10, 8)) (value : readLE heap (q 10) 8 = a)
    (found : FoundCoin G S V heap p bs txs hs t n input.input.prevout a)
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last →
      coinOf (t.entry input.input.prevout) = none → claim q last)
    (next : ∀ q last c, coinOf (t.entry input.input.prevout) = some c →
      CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new (k - 6 * G.fee) p bs txs hs
        t n last → CostKept u p last → HashLoopSaved (u 2) len j sum z y last →
      q 2 = u 2 + 18446744073709551376#64 → q 27 = G.thread →
      q 6 = BitVec.ofNat 64 (sum + inputPayToScriptHashSigOps input.input.scriptSig.code.val c) →
      Leads G.p G.lib ⟨0x2f9f5e#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f9fe0#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim) := by
  have shown := at_y.shown
  have own := at_y.own
  have point := saved.point
  have missing : coinOf (t.entry input.input.prevout) = none →
      ∀ q, q 2 = u 2 + 18446744073709551376#64 →
      q 27 = G.thread → Leads G.p G.lib ⟨0x2fa0be#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim) :=
    fun no q top thread => hashError_missing lib gl one two small (by omega) (by omega) frame args
      away link thread' state kept top thread (by rw [point]; region) (by rw [point]; region)
      fun q last out => finish q last out no
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx_, view, map⟩ := kept
  obtain ⟨size, index, total, place, -⟩ := saved
  delta costWrites costHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  unfold FoundCoin at found
  go_run
  cases entry : t.entry input.input.prevout with
  | none =>
    rw [entry] at found
    rw [ite_eq_left found]
    refine missing (by rw [entry]; rfl) _ ?_ ?_ <;> simp only [↓readPut]
  | some e =>
    rw [entry] at found
    obtain ⟨mem, at_, -⟩ := found
    rw [ite_eq_right at_.some]
    have flags := at_.flags
    have len' := at_.len
    have text' := at_.script
    obtain ⟨space, room, roomy', big'⟩ := at_.room
    have cells := at_.cells.toShown
    go_run
    cases spent : e.spent with
    | true =>
      rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
      refine missing (by rw [entry]; simp [coinOf, spent]) _ ?_ ?_ <;> simp only [↓readPut]
    | false =>
    rw [ite_eq_left ((flag_spent e).mpr spent)]
    have coin : coinOf (t.entry input.input.prevout) = some e.coin := by
      rw [entry]; simp [coinOf, spent]
    go_run
    have low := fits _ coin
    have counts : inputPayToScriptHashSigOps input.input.scriptSig.code.val e.coin =
        if isPayToScriptHash e.coin.output.scriptPubKey.code.val then
          payToScriptHashSigOpCount e.coin.output.scriptPubKey.code.val
            input.input.scriptSig.code.val else 0 := rfl
    generalize e.coin.output.scriptPubKey.code.val = key at *
    have other (kind : isPayToScriptHash key = false) (q : Nat → Word)
        (top : q 2 = u 2 + 18446744073709551376#64) (thread : q 27 = G.thread) :
        Leads G.p G.lib ⟨0x2fa032#64, q, heap⟩
          (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim) := by
      go_run 94
      refine next _ heap e.coin coin ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
        connect⟩, now.cheaper (Nat.sub_le _ _), pool, coins⟩ ⟨back, tx_, view, map⟩
        ⟨size, index, total, place, point⟩ (by tx_fact) (by tx_fact) ?_
      rw [counts, kind]
      rfl
    by_cases len23 : key.length = 23
    · obtain ⟨a₁, b₁, c₁, shown₁, own₁, first, second, last, test, ptr⟩ := hash_bytes text' len23
      rw [len23, ite_eq_left (by rfl)]
      go_run
      cases kind : isPayToScriptHash key with
      | false =>
        rw [kind] at test
        refine leads_branch (fun one => ?_) fun _ => ?_
        · go_run
          refine leads_branch (fun two => ?_) fun _ => ?_
          · go_run
            rw [ite_eq_right fun three => Bool.false_ne_true (test.mpr ⟨one, two, three⟩)]
            exact other kind _ (by tx_fact) (by tx_fact)
          · exact other kind _ (by tx_fact) (by tx_fact)
        · exact other kind _ (by tx_fact) (by tx_fact)
      | true =>
        obtain ⟨one, two, three⟩ := test.mp kind
        rw [ite_eq_left one]
        go_run
        rw [ite_eq_left two]
        go_run
        rw [ite_eq_left three]
        go_run
        rw [ite_eq_right ptr]
        rw [ite_eq_left kind] at counts
        obtain ⟨⟨len₂, -, cap, space₂, roomy, big⟩, text⟩ := at_y.script
        simp only [BitVec.add_assoc, addLiterals] at len₂ space₂
        have was := pool
        go_run
        go_keep pool leads_precise (cap := cap) (space := space) (script :=
          input.input.scriptSig.code.val) (key := key) lib.rt lib.tokens gl.table with q' last out
        · rw [len23]
        rw [← counts] at out
        go_run
        rw [ite_eq_left (by
          rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]
          omega)]
        refine next _ last e.coin coin ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
          code⟩, connect⟩, now, pool, coins.same lib.maps bytes⟩ ⟨?_, ?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_, ?_⟩ (by tx_fact) (by tx_fact) (by
            simp only [↓readPut]
            exact (BitVec.ofNat_add ..).symm)
        all_goals simp only [readMemory]
    · rw [ite_eq_right (length_off (k := 23) (by decide) (by omega) (by omega) len23)]
      exact other (hash_size len23) _ (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
