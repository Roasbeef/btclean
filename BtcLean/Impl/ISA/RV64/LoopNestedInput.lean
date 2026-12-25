import BtcLean.Impl.ISA.RV64.LoopNativeInput
import BtcLean.Impl.ISA.RV64.LoopNestedCall

/-!
  # Execute for a witness program inside P2SH on RV64

  The output has the P2SH form, and the input script is the canonical push of a redeem
  script with a version-zero witness program. This covers P2SH-P2WPKH and P2SH-P2WSH.
  The proofs of all opcode functions are part of this result. NewEngine rejects each
  other input script for such a redeem script.

  Checked claims:
  * Execute returns.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Script

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {depth cost inner e sum deep big room : Nat} {w : Turn}
  {link prog wit : Word} {program redeem : List UInt8} {items : List Item} {s : State}

/-- The rule for the redeem script and the witness, as a rule for the program. -/
theorem runsProgram_iff {ctx : Context} {witness : List (List UInt8)}
    (found : witnessProgram? redeem = some (0, program)) :
    RunsProgram ctx program witness redeem [] ↔ ProgramRule ctx program witness [program, []] := by
  have left := evalList_program (ctx := ctx) (stack := []) found (by decide)
  rw [evalList] at left
  unfold RunsProgram
  cases result : Interpreter.run { ctx with script := redeem } redeem (.initial [] 0) with
  | error e => rw [result] at left; cases left
  | ok st =>
    rw [result] at left
    have eq : st.stack = [program, []] := Except.ok.inj left
    change ProgramRule _ program _ st.stack ↔ _
    rw [eq]

/-- Execute returns nil exactly if `verifyScript` accepts the input. -/
theorem LoopNeeds.nested
    (N : LoopNeeds j lib S V E spend index scripts 1 depth cost inner e sum)
    (W : WitnessNeeds j lib V E spend e sum inner deep big)
    (h : NestedCall j scripts w link index prog program wit items room big s)
    (push : (scripts 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (scripts 1).1 = true)
    (found : witnessProgram? redeem = some (0, program)) (p2sh : j.ctx.flags.p2sh = true)
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1
        (items.map Item.bytes).reverse = .ok ()) s) s := by
  obtain ⟨two, first⟩ := h.list
  have checker : j.ctx.checker = spend.signatureChecker none none := N.signatures.checker
  have small : redeem.length ≤ 520 := by
    have := (Spend.witnessProgram_shape found).1
    omega
  have start : nextIndex scripts 0 2 = 0 := ite_eq_right fun yes => by
    obtain ⟨op, tail, eq, _⟩ := read_pushEncoding small
    rw [push, eq] at yes
    exact absurd yes.2 (List.cons_ne_nil _ _)
  have P := N.hashed two (scriptHash_empty lock N.rules.1)
  have leaves : evalList j.ctx [(scripts 0).1] [] = .ok [redeem] := by
    rw [push]
    exact evalList_push small
  have called := h.called
  rw [← start] at called
  refine (execute_redeemed (fun i lt => N.listed (by rw [two]; exact lt))
    (program_ends N.turns P first (fun _ _ lined small => N.redeemed lined small) (W.verify N)
      (fun _ _ _ _ _ _ lined small => N.follows (version := .witnessV0) (by decide)
        (fun _ => W.program) small (show 3 + 1 < 2 ^ 63 by decide) lined) lock found)
    N.turns P (fun stack eq x mem => ?_) N.entered first h.top called h.fresh h.asks h.cap
    h.records W.copy h.rich).mono fun t done => ?_
  · obtain rfl := Except.ok.inj (leaves.symm.trans eq)
    exact List.mem_singleton.mp mem
  refine ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  rw [leaves, push, nested_rule found lock p2sh active j.ctx.script, ← checker]
  change Accepted _ ∧ RunsProgram _ _ _ redeem [] ↔ _
  rw [runsProgram_iff found]
  have base := N.rules.1
  obtain ⟨⟨flags, version, checker, script⟩, eq⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [eq] at base ⊢
  dsimp only at base
  subst base
  unfold ProgramRule TopTrue segwit
  simp

/-- Execute returns nil exactly if the consensus rule accepts the input `index` of the
transaction, which spends the coin `coin`. -/
theorem LoopNeeds.nested_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, index, tx⟩ index scripts 1 depth cost inner
      e sum)
    (W : WitnessNeeds j lib V E ⟨coins.map Coin.output, index, tx⟩ e sum inner deep big)
    (h : NestedCall j scripts w link index prog program wit items room big s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness index = (items.map Item.bytes).reverse)
    (push : (scripts 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (scripts 1).1 = true)
    (found : witnessProgram? redeem = some (0, program)) (p2sh : j.ctx.flags.p2sh = true)
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.nested W h push lock found p2sh active
  have same : scriptCheck j.ctx.flags coins index tx = true ↔
      verifyScript j.ctx.flags ⟨coins.map Coin.output, index, tx⟩ (scripts 0).1 (scripts 1).1
        (items.map Item.bytes).reverse = .ok () := by
    rw [scriptCheck_eq _ ordered selected spent, ← sig, ← pk, witness]
    cases verifyScript j.ctx.flags ⟨coins.map Coin.output, index, tx⟩ (scripts 0).1 (scripts 1).1
      (items.map Item.bytes).reverse with
    | error e => simp [spendVerdict]
    | ok u => simp [spendVerdict]
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.RV64.Loop
