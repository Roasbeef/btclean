import BtcLean.Impl.ISA.RV64.Chain.BtcdInputMissing
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.RV64.Chain.Go.RepeatParams

/-!
  # The checks of one coin in btcd's CheckTransactionInputs on RV64

  Checked claims:
  * `leads_inputCheck`: the function adds the amount of a coin, or it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k height n i sum : Nat} {p a : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop} {o : OutPoint}
  {q : Nat → Word} {heap : Memory}

/-- The entry has the bit for the coins of a coinbase. -/
theorem flag_coinbase (e : CoinEntry) :
    (BitVec.ofNat 64 (flagByte e) &&& 1#64 = 0#64) ↔ e.coin.provenance.coinbase = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. The first inputs have the sum `sum`. -/
theorem leads_inputCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 240 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) (low : height < 2 ^ 31) (old : MaturityAt G S (u 13))
    (state : InputState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) depth new k p bs txs hs t n heap)
    (kept : InputKept u height p heap) (place : InputPlace G S (u 2) heap)
    (total : readLE heap (u 2 + 18446744073709551392#64) 8 = BitVec.ofNat 64 sum)
    (fits : sum ≤ maxMoney) (top : q 2 = u 2 + 18446744073709551280#64) (thread : q 27 = G.thread)
    (slot : Shown G.p.readable 8 (q 10, 8)) (value : readLE heap (q 10) 8 = a)
    (found : FoundCoin G S V heap p bs txs hs t n o a)
    (finish : ∀ q last hs', q 11 = ruleErrorTable → BlockCoins G S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G start last hs s) →
      (∀ c, coinOf (t.entry o) = some c → c.isMature height →
        ¬sum + c.output.value.toNat ≤ maxMoney) → claim q last)
    (next : ∀ q c, coinOf (t.entry o) = some c → c.isMature height →
      sum + c.output.value.toNat ≤ maxMoney → q 2 = u 2 + 18446744073709551280#64 →
      q 27 = G.thread → q 10 = BitVec.ofNat 64 (sum + c.output.value.toNat) →
      Leads G.p G.lib ⟨0x2f60da#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f6160#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim) := by
  have missing : (coinOf (t.entry o) = none) → ∀ q, q 2 = u 2 + 18446744073709551280#64 →
      q 27 = G.thread → Leads G.p G.lib ⟨0x2f63c8#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim) :=
    fun no q top thread => inputError_missing lib gl one two small deep (by omega) frame args away
      link thread' q heap new state kept top thread place fun q last hs' at_ coins fresh =>
        finish q last hs' at_ coins fresh fun c at_ => by rw [no] at at_; cases at_
  have state' := state
  have kept' := kept
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx_, number, view, params, map⟩ := kept
  have limits : Within S.I (0x5d0870#64, 1192) := gl.gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.gl.limitsShown
  have max : readLE S.start 0x5d08c8#64 8 = 2100000000000000#64 :=
    gl.gl.limits.read 88 8 2100000000000000 (by decide)
  have money : maxMoney = 2100000000000000 := by decide
  rw [money] at fits finish next
  obtain ⟨old, own, hundred⟩ := old
  have still := now.world.still
  unfold FoundCoin at found
  go_run
  cases entry : t.entry o with
  | none =>
    rw [entry] at found
    rw [ite_eq_left found]
    refine missing (by rw [entry]; rfl) _ ?_ ?_ <;> simp only [↓readPut]
  | some e =>
    rw [entry] at found
    obtain ⟨mem, at_, -⟩ := found
    rw [ite_eq_right at_.some]
    have flags := at_.flags
    have origin := at_.height
    have amount := at_.amount
    have cells := at_.cells.toShown
    go_run
    cases spent : e.spent with
    | true =>
      rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
      refine missing (by rw [entry]; simp [coinOf, spent]) _ ?_ ?_ <;> simp only [↓readPut]
    | false =>
    rw [ite_eq_left ((flag_spent e).mpr spent)]
    have coin : coinOf (t.entry o) = some e.coin := by rw [entry]; simp [coinOf, spent]
    have wide := e.coin.output.value.toNat_lt
    have amounts (q : Nat → Word) (mature : e.coin.isMature height)
        (top : q 2 = u 2 + 18446744073709551280#64) (thread : q 27 = G.thread) (at5 : q 5 = a) :
        Leads G.p G.lib ⟨0x2f61a4#64, q, heap⟩
          (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim) := by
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
      go_run
      refine leads_branch (fun minus => ?_) fun plus => ?_
      · rw [sign] at minus
        refine inputError_negative lib gl (by omega) (by omega) frame away link thread' _ _ _
          state' kept' ?_ ?_ trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
        all_goals simp only [↓readPut]
      rw [sign] at plus
      have int : (BitVec.ofNat 64 e.coin.output.value.toNat).toInt = e.coin.output.value.toNat := by
        rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
      go_run
      rw [int]
      refine leads_branch (fun more => ?_) fun few => ?_
      · refine inputError_value lib gl (by omega) (by omega) frame away link thread' _ _ _
          state' kept' ?_ ?_ trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
        all_goals simp only [↓readPut]
      go_run
      have int : (BitVec.ofNat 64 e.coin.output.value.toNat + BitVec.ofNat 64 sum).toInt =
          ((sum + e.coin.output.value.toNat : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_add] <;>
          simp only [BitVec.toNat_ofNat] <;> omega
      rw [int, toInt_small (by omega), ite_eq_right (by omega)]
      go_run
      rw [int]
      refine leads_branch (fun fits' => ?_) fun more => ?_
      · refine next _ e.coin coin mature (by omega) ?_ ?_ ?_
        all_goals simp only [↓readPut]
        rw [BitVec.ofNat_add, BitVec.add_comm]
      · go_run 0x26c
        refine inputError_sum lib gl (by omega) (by omega) frame away link thread' _ _ _
          state' kept' ?_ ?_ trivial fun q last hs' table coins fresh =>
            finish q last hs' table coins fresh (large (by omega))
        all_goals simp only [↓readPut]
    go_run
    refine leads_branch (fun plain => ?_) fun first => ?_
    · rw [flag_coinbase] at plain
      go_run 0x18c
      refine amounts _ (by simp [Coin.isMature, plain]) ?_ ?_ ?_ <;> simp only [↓readPut]
    rw [flag_coinbase, Bool.not_eq_false] at first
    go_run
    have early := at_.low
    have deepness : e.coin.isMature height ↔ e.coin.provenance.height + 100 ≤ height := by
      rw [Coin.isMature_iff]
      exact ⟨fun all => all first, fun all _ => all⟩
    rw [height_signed low, height_signed early, height_signed (by decide),
      show (BitVec.ofNat 64 coinbaseMaturity).toInt = 100 from by decide]
    have far : 100 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 height -
        BitVec.ofNat 64 e.coin.provenance.height))).toInt ↔ e.coin.isMature height := by
      rw [deepness]
      by_cases le : e.coin.provenance.height ≤ height
      · rw [behind_word low le, toInt_small (by omega)]
        omega
      · exact iff_of_false (fun most => by
          have := behind_neg (n := height) (d := e.coin.provenance.height) (by omega) early
          omega) (by omega)
    refine leads_branch (fun mature => ?_) fun young => ?_
    · refine amounts _ (far.mp mature) ?_ ?_ ?_ <;> simp only [↓readPut]
    · go_run 0x1b2
      refine inputError_young lib gl (by omega) (by omega) frame args away link thread' _ _ _
        state' kept' ?_ ?_ place fun q last hs' table coins fresh =>
          finish q last hs' table coins fresh fun c at' mature => ?_
      case refine_3 =>
        rw [coin] at at'
        cases at'
        exact absurd (far.mpr mature) young
      all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
