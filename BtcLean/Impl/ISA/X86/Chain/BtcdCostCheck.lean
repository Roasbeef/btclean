import BtcLean.Impl.ISA.RV64.Chain.HashBytes
import BtcLean.Impl.ISA.X86.Chain.BtcdCostMissing
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessCount

/-!
  # One input in btcd's GetSigOpCost on x86-64

  Checked claims:
  * `leads_costCheck`: the function counts the witness of one input, or it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView FoundCoin Given InputAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i len j D : ℕ} {p a d y sum : Word}
  {bs : List Word} {txs : List Tx} {tx : Tx} {t : CoinTable} {flags : BtcLean.Script.Flags}
  {claim : (Nat → Word) → Memory → Prop} {input : SegwitInput} {q : Nat → Word} {heap : Memory}
  {g g₀ : Flags} {fs : Word}

/-- What the loop keeps in the frame: the number of inputs, the index of this input, the sum of
the counts before, the array of the pointers to the inputs, and the pointer to this input. -/
structure CostSaved (x : Word) (len j : Nat) (sum d y : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551504#64) 8 = BitVec.ofNat 64 len
  /-- The index. -/
  index : readLE m (x + 18446744073709551488#64) 8 = BitVec.ofNat 64 j
  /-- The sum. -/
  total : readLE m (x + 18446744073709551496#64) 8 = sum
  /-- The array. -/
  list : readLE m (x + 18446744073709551528#64) 8 = d
  /-- The pointer. -/
  point : readLE m (x + 18446744073709551512#64) 8 = y

/-- The script of a coin is short. -/
abbrev ShortCoin (t : CoinTable) (o : OutPoint) : Prop :=
  ∀ c, coinOf (t.entry o) = some c → c.output.scriptPubKey.code.val.length < 2 ^ 31

/-- The witness items of an input are short. -/
abbrev ShortWitness (x : SegwitInput) : Prop := ∀ item ∈ x.witness.val, item.val.length < 2 ^ 31

/-- The count of `GetWitnessSigOpCount` for one input and its coin. -/
abbrev witnessCount (flags : BtcLean.Script.Flags) (x : SegwitInput) (c : Coin) : Nat :=
  countWitnessSigOps flags x.input.scriptSig.code.val c.output.scriptPubKey.code.val
    (x.witness.val.map (·.val))

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. -/
theorem leads_costCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (on : flags.witness = true)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 464 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 248 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (state : CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (saved : CostSaved (u 4) len j sum d y heap)
    (mid : Midway G 240 u start q heap)
    (at_y : InputAt G.base S y input) (short : input.input.scriptSig.code.val.length < 2 ^ 31)
    (short' : ShortCoin t input.input.prevout) (items : ShortWitness input)
    (slot : Shown (reads G.p) 8 (q 0, 8)) (value : readLE heap (q 0) 8 = a)
    (found : FoundCoin G.base S V heap p bs txs hs t n input.input.prevout a)
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last →
      coinOf (t.entry input.input.prevout) = none → claim q last)
    (next : ∀ q g last c, coinOf (t.entry input.input.prevout) = some c →
      CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth new (k - 6 * G.fee) p bs txs hs
        t n last → CostKept u p last → CostSaved (u 4) len j sum d y last →
      Midway G 240 u start q last →
      q 0 = BitVec.ofNat 64 (witnessCount flags input c) →
      Leads G.p G.lib ⟨0x7c6ccc#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7c6d47#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost claim) := by
  have shown : Shown (reads G.p) 8 (y, 96) := at_y.shown
  have own := at_y.own
  have point := saved.point
  have missing : coinOf (t.entry input.input.prevout) = none →
      ∀ q g, Midway G 240 u start q heap → Leads G.p G.lib ⟨0x7c6d5e#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost claim) :=
    fun no q g mid => costError_missing lib gl one two small (by omega) (by omega) ready big args
      state kept mid (by rw [point]; region) (by rw [point]; region)
      fun q last out => finish q last out no
  have state' := state
  have kept' := kept
  have saved' := saved
  have mid' := mid
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨tx_, view, map⟩ := kept
  obtain ⟨size, index, total, list, -⟩ := saved
  delta costWrites costHolds at *
  have still := now.world.still
  have skirts := now.skirts
  unfold FoundCoin at found
  have ready' := ready
  xgo_resume 240
  xgo_run
  cases entry : t.entry input.input.prevout with
  | none =>
    rw [entry] at found
    rw [ite_eq_left found]
    exact missing (by rw [entry]; rfl) _ _ (by xgo_midway)
  | some e =>
    rw [entry] at found
    obtain ⟨mem, at_, -⟩ := found
    rw [ite_eq_right at_.some]
    have marks := at_.flags
    have len' := at_.len
    have text' := at_.script
    obtain ⟨space, room, roomy', big'⟩ := at_.room
    have cells : Shown (reads G.p) 8 (a, 40) := at_.cells.toShown
    xgo_run
    cases spent : e.spent with
    | true =>
      rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
      exact missing (by rw [entry]; simp [coinOf, spent]) _ _ (by xgo_midway)
    | false =>
    rw [ite_eq_left ((flag_spent e).mpr spent)]
    have coin : coinOf (t.entry input.input.prevout) = some e.coin := by
      rw [entry]; simp [coinOf, spent]
    have small' := short' _ coin
    obtain ⟨⟨len₂, -, cap, space₂, roomy, big₂⟩, text⟩ := at_y.script
    simp only [BitVec.add_assoc, addLiterals] at len₂ space₂
    have count := at_y.witness.len
    simp only [BitVec.add_assoc, addLiterals] at count
    have was := pool
    xgo_run
    xgo_keep pool leads_witnessCount (flags := flags) (cap := cap)
      (script := input.input.scriptSig.code.val) (key := e.coin.output.scriptPubKey.code.val)
      (witness := input.witness) lib.rt lib.tokens gl.table with q' last out
    · exact at_y.witness.small
    · exact at_y.items
    refine next _ _ last e.coin coin ⟨⟨⟨sigs, scripts, merkle, sizes,
      code⟩, connect⟩, now, pool, coins.same lib.maps bytes⟩ ⟨?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩ (by xgo_midway) out
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
