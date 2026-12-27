import BtcLean.Impl.ISA.RV64.Chain.BtcdCostMissing
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessCount

/-!
  # One input in btcd's GetSigOpCost on RV64

  Checked claims:
  * `leads_costCheck`: the function counts the witness of one input, or it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i len j : Nat} {p a y z sum : Word}
  {bs : List Word} {txs : List Tx} {tx : Tx} {t : CoinTable} {flags : Flags}
  {claim : (Nat → Word) → Memory → Prop} {input : SegwitInput} {q : Nat → Word} {heap : Memory}

/-- What the loop keeps in the frame: the number of inputs, the index of this input, the sum of
the counts before, the place of the pointer to the input, and this pointer. -/
structure CostSaved (x : Word) (len j : Nat) (sum z y : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551512#64) 8 = BitVec.ofNat 64 len
  /-- The index. -/
  index : readLE m (x + 18446744073709551496#64) 8 = BitVec.ofNat 64 j
  /-- The sum. -/
  total : readLE m (x + 18446744073709551504#64) 8 = sum
  /-- The place of the pointer. -/
  place : readLE m (x + 18446744073709551536#64) 8 = z
  /-- The pointer. -/
  point : readLE m (x + 18446744073709551520#64) 8 = y

/-- The script of a coin is short. -/
abbrev ShortCoin (t : CoinTable) (o : OutPoint) : Prop :=
  ∀ c, coinOf (t.entry o) = some c → c.output.scriptPubKey.code.val.length < 2 ^ 31

/-- The witness items of an input are short. -/
abbrev ShortWitness (x : SegwitInput) : Prop := ∀ item ∈ x.witness.val, item.val.length < 2 ^ 31

/-- The count of `GetWitnessSigOpCount` for one input and its coin. -/
abbrev witnessCount (flags : Flags) (x : SegwitInput) (c : Coin) : Nat :=
  countWitnessSigOps flags x.input.scriptSig.code.val c.output.scriptPubKey.code.val
    (x.witness.val.map (·.val))

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. -/
theorem leads_costCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (on : flags.witness = true)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 408 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551376#64, 240))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (away : Separate (costWrites (u 2) 32) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread)
    (state : CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 32 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (saved : CostSaved (u 2) len j sum z y heap)
    (at_y : InputAt G S y input) (short : input.input.scriptSig.code.val.length < 2 ^ 31)
    (short' : ShortCoin t input.input.prevout) (items : ShortWitness input)
    (top : q 2 = u 2 + 18446744073709551376#64) (thread : q 27 = G.thread)
    (slot : Shown G.p.readable 8 (q 10, 8)) (value : readLE heap (q 10) 8 = a)
    (found : FoundCoin G S V heap p bs txs hs t n input.input.prevout a)
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last →
      coinOf (t.entry input.input.prevout) = none → claim q last)
    (next : ∀ q last c, coinOf (t.entry input.input.prevout) = some c →
      CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 32 depth new (k - 6 * G.fee) p bs txs hs
        t n last → CostKept u p last → CostSaved (u 2) len j sum z y last →
      q 2 = u 2 + 18446744073709551376#64 → q 27 = G.thread →
      q 10 = BitVec.ofNat 64 (witnessCount flags input c) →
      Leads G.p G.lib ⟨0x2f7a0e#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectSigCostBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f7a90#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectSigCostBase, u, start⟩ ws cost claim) := by
  have shown := at_y.shown
  have own := at_y.own
  have point := saved.point
  have missing : coinOf (t.entry input.input.prevout) = none →
      ∀ q, q 2 = u 2 + 18446744073709551376#64 →
      q 27 = G.thread → Leads G.p G.lib ⟨0x2f7aa4#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectSigCostBase, u, start⟩ ws cost claim) :=
    fun no q top thread => costError_missing lib gl one two small (by omega) (by omega) frame args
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
    have marks := at_.flags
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
    have small' := short' _ coin
    obtain ⟨⟨len₂, -, cap, space₂, roomy, big⟩, text⟩ := at_y.script
    simp only [BitVec.add_assoc, addLiterals] at len₂ space₂
    have count := at_y.witness.len
    simp only [BitVec.add_assoc, addLiterals] at count
    have was := pool
    go_run
    go_keep pool leads_witnessCount (flags := flags) (cap := cap)
      (script := input.input.scriptSig.code.val) (key := e.coin.output.scriptPubKey.code.val)
      (witness := input.witness) lib.rt lib.tokens gl.table with q' last out
    · exact ⟨rfl, rfl, text, short, roomy, big, rfl, text', small', rfl, at_y.witness.small,
        at_y.items, items⟩
    refine next _ last e.coin coin ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
      code⟩, connect⟩, now, pool, coins.same lib.maps bytes⟩ ⟨?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩ (by tx_fact) (by tx_fact) out
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
