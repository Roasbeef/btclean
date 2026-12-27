import BtcLean.Impl.ISA.X86.LoopSpendRun
import BtcLean.Script.Spend.ScriptCheck

/-!
  # btcd's Execute agrees with the Script rule on every bare spend on x86-64

  A spend is bare here if neither the P2SH rule nor the witness rule takes part
  in it. The input script and the output script are any two scripts. This covers
  P2PK, P2PKH, bare multisig, all timelocks and every nonstandard script.

  Checked claims:
  * For every bare spend Execute returns nil if and only if the spend passes the
    full Script check, with any signature cache for which CheckSignature meets
    its contract.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash scriptCheck verifyLegacy verifyScript
  verifyLegacyStacks witnessProgram?)
open BtcLean.Serialize

/-- Neither the P2SH rule nor the witness rule takes part in the spend. -/
def Bare (flags : Script.Flags) (lock : List UInt8) (witness : List (List UInt8)) : Prop :=
  (flags.p2sh = false ∨ isPayToScriptHash lock = false) ∧
    (flags.witness = false ∨ witnessProgram? lock = none ∧ witness = [])

/-- The full rule for a bare spend runs the two scripts and nothing else. -/
theorem Bare.rule {flags : Script.Flags} {ctx : SpendContext} {unlock lock : List UInt8}
    {witness : List (List UInt8)} (bare : Bare flags lock witness) :
    verifyScript flags ctx unlock lock witness =
      verifyLegacy flags (ctx.signatureChecker none none) unlock lock := by
  obtain ⟨hash, program⟩ := bare
  have none' : (flags.p2sh && isPayToScriptHash lock) = false := by
    rcases hash with off | other
    · rw [off, Bool.false_and]
    · rw [other, Bool.and_false]
  unfold verifyScript verifyLegacy
  cases verifyLegacyStacks flags (ctx.signatureChecker none none) unlock lock with
  | error e => rfl
  | ok stack =>
    rcases program with off | ⟨program, empty⟩
    · simp [bind, Except.bind, none', off, Except.map]
    · cases flags.witness <;> simp [bind, Except.bind, none', program, empty, Except.map]

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {pl : Place} {S : Scripts} {base F need i : Nat} {w : Turn} {link : Word} {s : State}
  {coins : List Coin} {tx : Tx} {coin : Coin} {input : TxIn} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- btcd's Execute agrees with the full Script check on every bare spend, with the
signature cache `sc`. CheckSignature meets its contract for the caches that
`C K heap` allows, wherever `C` allows `sc`. -/
theorem execute_bare_spendBy (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
    pl.rows = 1003) (P : ∀ k < 2, Prices ((spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S
      base need sc C).script S k) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (parsed : ∀ k < 2, Spend.Parses (S k).1) (full : (S 0).1 = [] → (S 1).1 ≠ [])
    (size : (S 0).1.length ≤ 10000 ∧ (S 1).1.length ≤ 10000)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1)
    (bare : Bare flags (S 1).1 (tx.inputWitness i))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : budget S F (H.charge 24) (nextIndex S 0 2 + 1) 2 + 2 * H.charge 24 ≤ w.spare)
    (h : Called ((spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F
      (need + 248) sc C).script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F
      (need + 248) sc C) w link (scriptCheck flags coins i tx = true) s) s := by
  refine (execute_spendBy r two tap rows P more parsed full size fresh top rich h plain
      checks).mono
    fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  rw [← bare.rule, Script.scriptCheck_eq flags ordered selected spent, left, right]
  cases verifyScript flags ⟨coins.map Coin.output, i, tx⟩ (S 0).1 (S 1).1 (tx.inputWitness i) with
  | error e => simp [Script.spendVerdict]
  | ok u => cases u; simp [Script.spendVerdict]

/-- btcd's Execute agrees with the full Script check on every bare spend. -/
theorem execute_bare_spend (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
    pl.rows = 1003) (P : ∀ k < 2, Prices ((spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S
      base need).script S k) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (parsed : ∀ k < 2, Spend.Parses (S k).1) (full : (S 0).1 = [] → (S 1).1 ≠ [])
    (size : (S 0).1.length ≤ 10000 ∧ (S 1).1.length ≤ 10000)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1)
    (bare : Bare flags (S 1).1 (tx.inputWitness i))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : budget S F (H.charge 24) (nextIndex S 0 2 + 1) 2 + 2 * H.charge 24 ≤ w.spare)
    (h : Called ((spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F
      (need + 248)).script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0) :
    Served p lib (Returned (spendJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F
      (need + 248)) w link (scriptCheck flags coins i tx = true) s) s :=
  execute_bare_spendBy r two tap rows P more parsed full size ordered selected spent left right
    bare fresh top rich h plain fun K heap _ => (r.signing K heap).checks

end BtcLean.Impl.ISA.X86.Loop
