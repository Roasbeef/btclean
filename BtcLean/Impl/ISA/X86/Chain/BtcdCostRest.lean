import BtcLean.Impl.ISA.BlockRules.CoinCosts
import BtcLean.Impl.ISA.X86.Chain.BtcdCostEach
import BtcLean.Impl.ISA.X86.Chain.BtcdCountTx
import BtcLean.Impl.ISA.X86.Chain.BtcdHashAll

/-!
  # The witnesses in btcd's GetSigOpCost on x86-64

  Checked claims:
  * `leads_costRest`: the function adds the witness counts to the cost of the scripts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins BoxAt CoinMapView Fresh Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start heap : Memory}
  {ws hs hs₀ new : List (Word × Nat)} {cost depth k n i sum D : ℕ} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {flags : BtcLean.Script.Flags} {q : Nat → Word}
  {g g₀ : Flags} {fs : Word}

/-- The function takes at most this much from the heap. -/
def sigCost (G : Program) (tx : Tx) : Nat :=
  countCost G tx + (scriptHashCost G tx + scriptHashCost G tx)

/-- The scripts of the coins and the witness items of a transaction are short. -/
structure ShortSpends (t : CoinTable) (tx : Tx) : Prop where
  /-- The scripts of the coins. -/
  coins : ∀ x ∈ slots tx, ShortCoin t x.input.prevout
  /-- The witness items. -/
  items : ∀ x ∈ slots tx, ShortWitness x

/-- The result of `GetSigOpCost`. The function returns an error if there is no cost. -/
def CostResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat)
    (total : Option Nat) (q : Nat → Word) (last : Memory) : Prop :=
  (match total with
    | some c => q 3 = 0#64 ∧ q 0 = BitVec.ofNat 64 c
    | none => q 3 = ruleErrorTable) ∧
    ∃ hs', BlockCoins G.base S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G.base m last hs s

set_option maxRecDepth 65536 in
/-- The scripts have the cost `sum`. -/
theorem leads_costRest (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (box : BoxAt G.base S (u 0) tx) (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx)
    (small : tx.strippedSize < 2 ^ 31) (many : tx.body.inputs.val.length < 2 ^ 31)
    (short : ShortSpends t tx) (deep : G.deep + 464 ≤ depth) (cheap : scriptHashCost G tx ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 248 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (u 1, 8))
    (state : CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (mid : Midway G 240 u start q heap)
    (total : q 0 = BitVec.ofNat 64 sum)
    (first : readLE heap (u 4 + 16#64) 1 = if tx.Coinbase then 1#64 else 0#64)
    (segwit : readLE heap (u 4 + 33#64) 1 = if flags.witness then 1#64 else 0#64)
    (old : ∀ s ∈ hs, Fresh G.base start heap hs₀ s) :
    Leads G.p G.lib ⟨0x7c6c34#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost
        (CostResult G S V start p bs txs hs₀ t n
          ((t.witnessCost? flags tx).map (sum + ·)))) := by
  have done : ∀ (q : Nat → Word) (g : Flags) (last : Memory) (new : List (Word × Nat))
      (k total : Nat),
      CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth new k p bs txs hs t n last →
      Midway G 240 u start q last → q 0 = BitVec.ofNat 64 total →
      Leads G.p G.lib ⟨0x7c6c87#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost
          (CostResult G S V start p bs txs hs₀ t n (some total))) := by
    intro q g last new k total state mid at0
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
    delta costWrites costHolds at *
    have ready' := ready
    xgo_resume 240
    xgo_run
    xgo_return
    exact ⟨⟨rfl, by simp only [↓readPut]; try exact at0⟩, hs, coins,
      fun s one => (old s one).last (pool.held s one)⟩
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length := slots_length tx
  have state' := state
  have kept' := kept
  have mid' := mid
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  obtain ⟨tx_, saved, map⟩ := kept
  delta costWrites costHolds at *
  have ready' := ready
  xgo_resume 240
  xgo_run
  cases on : flags.witness with
  | false =>
    rw [ite_eq_left (by decide)]
    rw [show t.witnessCost? flags tx = some 0 from ite_eq_left (.inr on)]
    exact done _ _ heap new k sum state' (by xgo_midway) (by simp only [↓readPut]; try exact total)
  | true =>
    rw [ite_eq_right (by decide)]
    xgo_run
    by_cases yes : tx.Coinbase
    · rw [ite_eq_right (by rw [ite_eq_left yes]; decide)]
      rw [show t.witnessCost? flags tx = some 0 from ite_eq_left (.inl yes)]
      exact done _ _ heap new k sum state' (by xgo_midway) (by simp only [↓readPut]; try exact
        total)
    · rw [ite_eq_left (by rw [ite_eq_right yes]; rfl)]
      xgo_run 340
      refine leads_name (fun mid => CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth
          new k p bs txs hs t n mid ∧ CostKept u p mid ∧
          readLE mid (u 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 (slots tx).length ∧
          readLE mid (u 4 + 18446744073709551528#64) 8 = S.data (S.data (u 0) + 8#64) ∧
          readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
          readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.stores ?_,
          pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?rest
      case same =>
        exact pool.same (w := [(u 4 + 18446744073709551368#64, 248)]) (by region) (by region)
      case rest =>
        clear now pool coins sigs scripts merkle sizes code connect map tx_ saved
        intro mid ⟨state, kept, count, list, back, saved⟩
        have cost : t.witnessCost? flags tx = if t.HasCoins (slots tx) then
            some (t.witnessSum flags (slots tx)) else none := ite_eq_right (by simp [yes, on])
        rw [cost]
        refine leads_costEach (xs := slots tx) (d := S.data (S.data (u 0) + 8#64)) (i := i)
          (tx := tx) (flags := flags) lib gl on one two small deep ready' big args view ins
          (by rw [length]; exact many) ?_ short.coins short.items (slots tx).length 0 k
          (BitVec.ofNat 64 sum) _ _ mid new (Nat.zero_add _) (by rw [length]; exact cheap) state
          kept (by xgo_midway) count list ⟨?_, ?_, ?_, ?_⟩ (fun q last out no => ?_)
          fun q g last new k all state mid at0 => ?_
        case refine_6 =>
          rw [List.drop_zero] at no
          obtain ⟨table, hs', coins, fresh⟩ := out
          rw [ite_eq_right no]
          exact ⟨table, hs', coins, fun s mem => (fresh s mem).trace old⟩
        case refine_7 =>
          rw [List.drop_zero] at all at0
          rw [ite_eq_left all]
          refine done q g last new k _ state mid ?_
          rw [at0, BitVec.ofNat_add]
        · intro x mem
          have := (script_size_le tx).1 x.input (by
            rw [← slots_inputs]; exact List.mem_map_of_mem mem)
          omega
        all_goals simp only [↓readPut]
        try exact total
      all_goals first | simp only [readMemory] | region

/-- The code multiplies by four with a shift. -/
theorem shift_four (n : Nat) : BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (n * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]

end BtcLean.Impl.ISA.X86.Chain
