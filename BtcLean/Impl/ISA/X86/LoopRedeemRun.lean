import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.Spend.PushOnly
import BtcLean.Impl.ISA.X86.LoopRedeemSupply
import BtcLean.Impl.ISA.X86.LoopSpendHash

/-!
  # btcd's Execute for every P2SH spend without witness data on x86-64

  This is the end result for P2SH. The redeem script is any script of at most
  520 bytes, for example multisig, and every opcode is covered. No opcode proof
  is assumed. The assumptions are the program in memory, the engine with its
  transaction and its two scripts, the contracts of the library, and enough
  stack and heap.

  Checked claims:
  * Execute returns nil if and only if `scriptCheck` accepts the input. A redeem
    script that btcd cannot parse is an error for both. This holds with any
    signature cache for which CheckSignature meets its contract.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {pl : Place} {S : Scripts}
  {base F need c : Nat} {w : Turn} {link : Word} {s : State} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- btcd's Execute agrees with the Script rule on every P2SH spend without witness
data. The input script has only pushes, as btcd demands before it runs a P2SH
input. The engine holds the signature cache `sc`, and CheckSignature meets its contract for the
caches that `C` allows. -/
theorem execute_scriptHash_spendBy (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
      pl.rows = 1003)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S base need sc C).next
        ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none,
          script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1) (size : (S 0).1.length ≤ 10000)
    (push : isPushOnly (S 0).1 = true) (lock : isPayToScriptHash (S 1).1 = true)
    (active : flags.p2sh = true)
    (legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        (S 0).1 [] = .ok (redeem :: rest) → witnessProgram? redeem = none)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ w.spare)
    (h : Called ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248) sc
      C).script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0) (limit : readLE s.mem (pl.vm + 144) 8 = 2)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned
      (redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248) sc C) w link
      (scriptCheck flags coins i tx = true) s) s := by
  have facts : RedeemInputs p ⟨coins.map Coin.output, i, tx⟩ pl S w.I s.mem sc C := h.ready.extra
  have lined := (facts.inputs.entry 0 (by omega)).lined
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Spend.parses_of_isPushOnly push
    · exact Spend.parses_of_scriptHash lock
  exact execute_scriptHash (redeem_needsBy (fun _ _ h => h) r grows facts.image.user two tap rows
    lined P more copy parsed size lock checks)
      (fun _ _ h => h.inputs.image.text (by simp [loopTexts])) fresh top
    rich h plain limit rfl ordered selected spent left right size push active legacy

/-- btcd's Execute agrees with the Script rule on every P2SH spend without witness
data. The input script has only pushes, as btcd demands before it runs a P2SH
input. -/
theorem execute_scriptHash_spend (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
      pl.rows = 1003)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S base need).next
        ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none,
          script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1) (size : (S 0).1.length ≤ 10000)
    (push : isPushOnly (S 0).1 = true) (lock : isPayToScriptHash (S 1).1 = true)
    (active : flags.p2sh = true)
    (legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        (S 0).1 [] = .ok (redeem :: rest) → witnessProgram? redeem = none)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ w.spare)
    (h : Called ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248)).script S
      (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0) (limit : readLE s.mem (pl.vm + 144) 8 = 2) :
    Served p lib (Returned
      (redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248)) w link
      (scriptCheck flags coins i tx = true) s) s :=
  execute_scriptHash_spendBy r grows two tap rows P more copy ordered selected spent left right size
    push lock active legacy fresh top rich h plain limit fun K heap _ => (r.signing K heap).checks

end BtcLean.Impl.ISA.X86.Loop
