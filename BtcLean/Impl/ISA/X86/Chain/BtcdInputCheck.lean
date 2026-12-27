import BtcLean.Impl.ISA.RV64.Chain.Go.RepeatParams
import BtcLean.Impl.ISA.X86.Chain.BtcdInputMissing
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark

/-!
  # The checks of one coin in btcd's CheckTransactionInputs on x86-64

  Checked claims:
  * `leads_inputCheck`: the function adds the amount of a coin, or it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView FoundCoin Fresh Given MaturityAt flagByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k height n i sum : Nat} {p a : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop} {o : OutPoint}
  {q : Nat → Word} {heap : Memory} {g g₀ : Flags} {fs : Word} {D : Nat}

/-- The bit for the coins of a coinbase in the byte of the flags. -/
theorem flag_coinbase (e : CoinEntry) : BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&&
    1#8 = 0#8 ↔ e.coin.provenance.coinbase = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

/-- The difference of two heights is a signed number of four bytes. -/
theorem gap_signed {n d : Nat} (low : n < 2 ^ 31) (early : d < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 n) - BitVec.setWidth 32 (BitVec.ofNat 64 d)).toInt =
      (n : Int) - d := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split <;> omega

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. The first inputs have the sum `sum`. -/
theorem leads_inputCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 248 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32)) (low : height < 2 ^ 31)
    (old : MaturityAt G.base S (u 7))
    (state : InputState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) depth new k p bs txs hs t n heap)
    (kept : InputKept u height p heap) (place : InputPlace G S (u 4) heap)
    (total : readLE heap (u 4 + 18446744073709551384#64) 8 = BitVec.ofNat 64 sum)
    (fits : sum ≤ maxMoney) (mid : Midway G 336 u start q heap)
    (slot : Shown (reads G.p) 8 (q 0, 8)) (value : readLE heap (q 0) 8 = a)
    (found : FoundCoin G.base S V heap p bs txs hs t n o a)
    (finish : ∀ q last hs', q 3 = ruleErrorTable → BlockCoins G.base S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G.base start last hs s) →
      (∀ c, coinOf (t.entry o) = some c → c.isMature height →
        ¬sum + c.output.value.toNat ≤ maxMoney) → claim q last)
    (next : ∀ q g c, coinOf (t.entry o) = some c → c.isMature height →
      sum + c.output.value.toNat ≤ maxMoney → Midway G 336 u start q heap →
      q 0 = BitVec.ofNat 64 (sum + c.output.value.toNat) →
      Leads G.p G.lib ⟨0x7c49f6#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7c4a78#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim) := by
  have missing (no : coinOf (t.entry o) = none) (q : Nat → Word) (g : Flags)
      (mid : Midway G 336 u start q heap) : Leads G.p G.lib ⟨0x7c4e22#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim) :=
    inputError_missing lib gl one two small deep (by omega) ready big args q g heap new state kept
      mid place fun q last hs' at_ coins fresh =>
        finish q last hs' at_ coins fresh fun c at_ => by rw [no] at at_; cases at_
  have state' := state
  have kept' := kept
  have mid' := mid
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  obtain ⟨tx_, number, view, params, map⟩ := kept
  have money : maxMoney = 2100000000000000 := by decide
  rw [money] at fits finish next
  obtain ⟨old, own, hundred⟩ := old
  replace old : Shown (reads G.p) 2 (u 7 + 120#64, 2) := old
  have still := now.world.still
  unfold FoundCoin at found
  have ready' := ready
  xgo_resume 336
  xgo_run
  cases entry : t.entry o with
  | none =>
    rw [entry] at found
    rw [ite_eq_left found]
    exact missing (by rw [entry]; rfl) _ _ (by xgo_midway)
  | some e =>
    rw [entry] at found
    obtain ⟨mem, at_, -⟩ := found
    rw [ite_eq_right at_.some]
    have flags := at_.flags
    have origin := at_.height
    have amount := at_.amount
    have cells : Shown (reads G.p) 8 (a, 40) := at_.cells.toShown
    xgo_run
    cases spent : e.spent with
    | true =>
      rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
      exact missing (by rw [entry]; simp [coinOf, spent]) _ _ (by xgo_midway)
    | false =>
    rw [ite_eq_left ((flag_spent e).mpr spent)]
    have coin : coinOf (t.entry o) = some e.coin := by rw [entry]; simp [coinOf, spent]
    have wide := e.coin.output.value.toNat_lt
    have amounts (q : Nat → Word) (g : Flags) (mature : e.coin.isMature height)
        (mid : Midway G 336 u start q heap) (at2 : q 2 = a) :
        Leads G.p G.lib ⟨0x7c4ad7#64, q, g, heap, fs⟩
          (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim) := by
      have large (no : ¬sum + e.coin.output.value.toNat ≤ 2100000000000000) :
          ∀ c, coinOf (t.entry o) = some c → c.isMature height →
            ¬sum + c.output.value.toNat ≤ 2100000000000000 := fun c at_ _ => by
        rw [coin] at at_
        cases at_
        exact no
      have sign : (BitVec.ofNat 64 e.coin.output.value.toNat).toInt < 0 ↔
          2 ^ 63 ≤ e.coin.output.value.toNat := by
        rw [BitVec.toInt_neg_iff, BitVec.toNat_ofNat]
        omega
      have ready' := ready
      xgo_resume 336
      xgo_run
      refine leads_branch (fun minus => ?_) fun plus => ?_
      · rw [sign] at minus
        exact inputError_negative lib gl (by omega) (by omega) ready big _ _ _ _ state' kept'
          (by xgo_midway) trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
      rw [sign] at plus
      have int : (BitVec.ofNat 64 e.coin.output.value.toNat).toInt = e.coin.output.value.toNat := by
        rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
      xgo_run
      rw [int]
      refine leads_branch (fun more => ?_) fun few => ?_
      · exact inputError_value lib gl (by omega) (by omega) ready big _ _ _ _ state' kept'
          (by xgo_midway) trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
      xgo_run
      have int : (BitVec.ofNat 64 e.coin.output.value.toNat + BitVec.ofNat 64 sum).toInt =
          ((sum + e.coin.output.value.toNat : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_add] <;>
          simp only [BitVec.toNat_ofNat] <;> omega
      rw [int, toInt_small (by omega), ite_eq_right (by omega)]
      xgo_run
      rw [int]
      refine leads_branch (fun fits' => ?_) fun more => ?_
      · refine next _ _ e.coin coin mature (by omega) (by xgo_midway) ?_
        simp only [↓readPut]
        rw [BitVec.ofNat_add, BitVec.add_comm]
      · xgo_run 784
        exact inputError_sum lib gl (by omega) (by omega) ready big _ _ _ _ state' kept'
          (by xgo_midway) trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
    xgo_run
    refine leads_branch (fun plain => ?_) fun first => ?_
    · rw [flag_coinbase] at plain
      xgo_run 439
      exact amounts _ _ (by simp [Coin.isMature, plain]) (by xgo_midway) (by simp only [↓readPut])
    rw [flag_coinbase, Bool.not_eq_false] at first
    xgo_run
    have early := at_.low
    rw [gap_signed low early, show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 16
      (BitVec.ofNat 64 coinbaseMaturity)))).toInt = 100 from by decide]
    have deepness : e.coin.isMature height ↔ e.coin.provenance.height + 100 ≤ height := by
      rw [Coin.isMature_iff]
      exact ⟨fun all => all first, fun all _ => all⟩
    refine leads_branch (fun mature => ?_) fun young => ?_
    · exact amounts _ _ (deepness.mpr (by omega)) (by xgo_midway) (by simp only [↓readPut])
    · xgo_run 507
      refine inputError_young lib gl (by omega) (by omega) ready big args _ _ _ _ state' kept'
        (by xgo_midway) place fun q last hs' table coins fresh =>
          finish q last hs' table coins fresh fun c at' mature => ?_
      rw [coin] at at'
      cases at'
      have := deepness.mp mature
      omega

end BtcLean.Impl.ISA.X86.Chain
