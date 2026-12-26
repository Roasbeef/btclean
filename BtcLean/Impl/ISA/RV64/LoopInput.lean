import BtcLean.Impl.ISA.RV64.InputCall
import BtcLean.Impl.ISA.RV64.LoopLegacy
import BtcLean.Impl.ISA.RV64.LoopSteps
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # Execute of btcd on RV64 for any input without a witness program

  The input script, the output script and the redeem script are arbitrary. The
  premises concern only the linked image, the library, the transaction, the heap
  budget and the stack size.

  Checked claims:
  * Execute returns nil if and only if the consensus rule accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Script

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {mark : Word} {depth cost inner e sum : Nat} {w : Turn} {link : Word}
  {big : Nat} {s : State}

/-- The two scripts decide if P2SH and SegWit do not apply. -/
theorem verifyScript_plain {flags : Flags} {ctx : SpendContext} {sig pk : List UInt8}
    {witness : List (List UInt8)} (hash : (flags.p2sh && isPayToScriptHash pk) = false)
    (bare : flags.witness = false ∨ witness = [] ∧ witnessProgram? pk = none) :
    verifyScript flags ctx sig pk witness =
      verifyLegacy flags (ctx.signatureChecker none none) sig pk := by
  unfold verifyScript verifyLegacy
  cases verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk with
  | error e => rfl
  | ok stack =>
    rcases bare with off | ⟨rfl, none⟩
    · simp [bind, Except.bind, hash, off, Except.map]
    · cases on : flags.witness <;> simp [bind, Except.bind, none, hash, Except.map]

/-- Execute returns nil exactly if `verifyScript` accepts the input. NewEngine sets
the mark, and for a P2SH input it demands an input script that only pushes data. -/
theorem LoopNeeds.verifies {witness : List (List UInt8)}
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (h : InputCall j scripts w link big s)
    (marked : mark = if j.ctx.flags.p2sh && isPayToScriptHash (scripts 1).1 then 1 else 0)
    (push : (j.ctx.flags.p2sh && isPayToScriptHash (scripts 1).1) = true →
      isPushOnly (scripts 0).1 = true)
    (bare : j.ctx.flags.witness = false ∨ witness = [] ∧ witnessProgram? (scripts 1).1 = none ∧
      (isPayToScriptHash (scripts 1).1 = true → ∀ redeem rest, eval j.ctx.flags .base
        (spend.signatureChecker none none) 0 (scripts 0).1 [] = .ok (redeem :: rest) →
          witnessProgram? redeem = none)) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1 witness = .ok ()) s) s := by
  obtain ⟨two, first, some⟩ := h.list
  have steps : ∀ i < 2, StepNeeds (Job.at_ j scripts i) lib := fun i lt =>
    N.listed (by rw [two]; exact lt)
  have checker : j.ctx.checker = spend.signatureChecker none none := N.signatures.checker
  have size : ∀ i < 2, (scripts i).1.length ≤ 10000 := fun i lt =>
    (N.sizes i (by rw [two]; exact lt)).1
  cases hash : j.ctx.flags.p2sh && isPayToScriptHash (scripts 1).1 with
  | true =>
    rw [hash] at marked
    subst marked
    obtain ⟨active, lock⟩ := Bool.and_eq_true_iff.mp hash
    exact execute_scriptHash steps (fun _ _ lined small => N.redeemed lined small) N.turns
      (N.hashed two (scriptHash_empty lock N.rules.1)) N.entered first h.top h.called h.fresh
      h.plain h.cap h.records h.copy h.rich checker (size 0 (by decide)) (push hash) active lock
      (bare.imp_right fun ⟨dry, _, inner⟩ => ⟨dry, inner lock⟩)
  | false =>
    rw [hash] at marked
    subst marked
    rw [verifyScript_plain hash (bare.imp_right fun ⟨dry, plain, _⟩ => ⟨dry, plain⟩), ← checker]
    refine execute_legacy (left := 3 * j.H.charge 24) two first steps N.turns N.checked N.entered
      (fun I m extra => (N.given I m extra).marked.2) some
      ⟨size 0 (by decide), size 1 (by decide)⟩ le_rfl h.fresh h.top ?_ h.called h.plain
    have rich := h.rich
    unfold hashBudget redeemBudget at rich
    unfold nextIndex
    split
    · change 0 + 3 * j.H.charge 24 ≤ w.spare
      omega
    · change (scripts 1).1.length * j.fee + j.H.charge 24 + 0 + 3 * j.H.charge 24 ≤ w.spare
      omega

/-- Execute returns nil exactly if the consensus rule accepts the input `i` of the
transaction. The input spends the coin `coin`. -/
theorem LoopNeeds.accepts {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, i, tx⟩ index scripts mark depth cost inner e
      sum)
    (h : InputCall j scripts w link big s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (marked : mark = if j.ctx.flags.p2sh && isPayToScriptHash (scripts 1).1 then 1 else 0)
    (push : (j.ctx.flags.p2sh && isPayToScriptHash (scripts 1).1) = true →
      isPushOnly (scripts 0).1 = true)
    (bare : j.ctx.flags.witness = false ∨ tx.inputWitness i = [] ∧
      witnessProgram? (scripts 1).1 = none ∧ (isPayToScriptHash (scripts 1).1 = true →
        ∀ redeem rest, eval j.ctx.flags .base (SpendContext.signatureChecker
          ⟨coins.map Coin.output, i, tx⟩ none none) 0 (scripts 0).1 [] = .ok (redeem :: rest) →
            witnessProgram? redeem = none)) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins i tx = true) s) s := by
  have done := N.verifies h marked push bare
  have same : scriptCheck j.ctx.flags coins i tx = true ↔
      verifyScript j.ctx.flags ⟨coins.map Coin.output, i, tx⟩ (scripts 0).1 (scripts 1).1
        (tx.inputWitness i) = .ok () := by
    rw [scriptCheck_eq _ ordered selected spent, ← sig, ← pk]
    cases verifyScript j.ctx.flags ⟨coins.map Coin.output, i, tx⟩ (scripts 0).1 (scripts 1).1
      (tx.inputWitness i) with
    | error e => simp [spendVerdict]
    | ok u => simp [spendVerdict]
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.RV64.Loop
