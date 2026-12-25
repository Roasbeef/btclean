import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.Spend.ParseFailure
import BtcLean.Script.Interpreter.ElementSize
import BtcLean.Script.Spend.ScriptCheck

/-!
  # The verdict on a P2SH input

  For a P2SH input btcd's engine runs three scripts. The input script leaves a
  stack. The output script has to accept this stack. Then the top item runs as
  the redeem script on the items below it. This module compares that with
  `verifyScript`. It does not depend on the architecture.

  Checked claims:
  * If the input script has only pushes and there is no witness program, then the
    three scripts pass exactly if `verifyScript` accepts the input.
  * An output script for P2SH fails on the empty stack.
  * A redeem script with an incomplete opcode never passes.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Spend (parses_of_run)
open BtcLean.Script
open BtcLean.Script.Interpreter (run run_cons_of_read step eval_fits)

/-- The rule for the stack that the input script left. The output script accepts
it, and the redeem script on its top accepts the other items. -/
def Redeems (ctx : Context) (pk : List UInt8) : List (List UInt8) → Prop
  | [] => False
  | redeem :: rest => Accepted (evalList ctx [pk] (redeem :: rest)) ∧
      Accepted (evalList ctx [redeem] rest)

/-- The rule for all three scripts, on the result of the input script. -/
def Redeemed (ctx : Context) (pk : List UInt8) :
    Except ScriptError (List (List UInt8)) → Prop
  | .ok stack => Redeems ctx pk stack
  | .error _ => False

variable {flags : Flags} {ctx : SpendContext} {checker : SignatureChecker}
  {sig pk some script redeem : List UInt8} {stack rest witness : List (List UInt8)}
  {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}

/-- A single script runs as `eval` does. -/
theorem evalList_eval (size : script.length ≤ 10000) (some : List UInt8) :
    evalList ⟨flags, .base, checker, some⟩ [script] stack =
      eval flags .base checker 0 script stack := by
  rw [eval_run size some, evalList]
  cases run { (⟨flags, .base, checker, some⟩ : Context) with script := script } script
      (.initial stack 0) <;> rfl

/-- A script with an incomplete opcode does not pass. -/
theorem parses_accepted {ctx : Context} (h : Accepted (evalList ctx [script] stack)) :
    Spend.Parses script := by
  rw [evalList] at h
  cases eq : run { ctx with script := script } script (.initial stack 0) with
  | error e =>
    rw [eq] at h
    exact h.elim
  | ok st => exact parses_of_run eq

/-- The shape of an output script for P2SH. -/
theorem scriptHash_head (lock : isPayToScriptHash pk = true) :
    ∃ tail, pk = 0xa9 :: 0x14 :: tail ∧ tail.length = 21 := by
  simp only [isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
  obtain ⟨⟨⟨size, one⟩, two⟩, _⟩ := lock
  match pk, size, one, two with
  | a :: b :: tail, size, one, two =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at one two
    subst one two
    exact ⟨tail, rfl, by simpa using size⟩

/-- An output script for P2SH is no witness program. -/
theorem scriptHash_plain (lock : isPayToScriptHash pk = true) : witnessProgram? pk = none := by
  obtain ⟨tail, rfl, size⟩ := scriptHash_head lock
  simp [witnessProgram?]

/-- An output script for P2SH fails on the empty stack. -/
theorem scriptHash_empty {ctx : Context} (lock : isPayToScriptHash pk = true)
    (base : ctx.sigVersion = .base) : ∃ e, evalList ctx [pk] [] = .error e := by
  obtain ⟨tail, rfl, size⟩ := scriptHash_head lock
  have fails (n : Nat) : step { ctx with script := 0xa9 :: 0x14 :: tail } ⟨0xa9, []⟩ n
      (.initial [] 0) = .error .invalidStackOperation := by
    obtain ⟨flags, version, checker, script⟩ := ctx
    subst base
    rfl
  exact ⟨.invalidStackOperation, by
    rw [evalList, run_cons_of_read (after := 0x14 :: tail) (token := ⟨0xa9, []⟩) _ rfl, fails]⟩

/-- The three scripts of a P2SH input without a witness program pass exactly if
`verifyScript` accepts it. -/
theorem redeemed_iff (one : sig.length ≤ 10000) (push : isPushOnly sig = true)
    (active : flags.p2sh = true) (lock : isPayToScriptHash pk = true)
    (plain : flags.witness = false ∨ witness = [] ∧ ∀ redeem rest,
      eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok (redeem :: rest) →
        witnessProgram? redeem = none) (some : List UInt8) :
    Redeemed ⟨flags, .base, ctx.signatureChecker none none, some⟩ pk
      (evalList ⟨flags, .base, ctx.signatureChecker none none, some⟩ [sig] []) ↔
      verifyScript flags ctx sig pk witness = .ok () := by
  have two : pk.length ≤ 10000 := by
    obtain ⟨tail, rfl, size⟩ := scriptHash_head lock
    simp only [List.length_cons]
    omega
  have dry := scriptHash_empty (ctx := ⟨flags, .base, ctx.signatureChecker none none, some⟩) lock
    rfl
  rw [evalList_eval two] at dry
  rw [evalList_eval one]
  unfold verifyScript verifyLegacyStacks
  cases first : eval flags .base (ctx.signatureChecker none none) 0 sig [] with
  | error e => exact ⟨False.elim, nofun⟩
  | ok stack =>
  cases stack with
  | nil =>
    obtain ⟨e, bad⟩ := dry
    refine ⟨False.elim, ?_⟩
    dsimp only
    rw [bad]
    nofun
  | cons redeem rest =>
  have three : redeem.length ≤ 10000 := by
    have := (eval_fits (by simp) (by simp) first).2 redeem (.head _)
    omega
  dsimp only [Redeemed, Redeems]
  rw [evalList_eval two, evalList_eval three]
  cases second : eval flags .base (ctx.signatureChecker none none) 0 pk (redeem :: rest) with
  | error e => exact ⟨fun h => h.1.elim, nofun⟩
  | ok out =>
  cases out with
  | nil => exact ⟨fun h => h.1.elim, nofun⟩
  | cons top _ =>
  dsimp only [Accepted, TopTrue]
  cases yes : castToBool top with
  | false => exact ⟨fun h => absurd h.1.1 (by simp), nofun⟩
  | true =>
  have clear : flags.witness = false ∨ witness = [] ∧ witnessProgram? redeem = none :=
    plain.imp_right fun h => ⟨h.1, h.2 redeem rest first⟩
  have none := scriptHash_plain lock
  cases third : eval flags .base (ctx.signatureChecker .none .none) 0 redeem rest with
  | error e =>
    refine ⟨fun h => h.2.elim, ?_⟩
    rcases clear with off | ⟨rfl, _⟩
    · simp [off, active, lock, verifyPayToScriptHash, push, third, bind, Except.bind]
    · cases on : flags.witness <;>
        simp [none, active, lock, verifyPayToScriptHash, push, third, bind, Except.bind]
  | ok final =>
  cases final with
  | nil =>
    refine ⟨fun h => h.2.elim, ?_⟩
    rcases clear with off | ⟨rfl, _⟩
    · simp [off, active, lock, verifyPayToScriptHash, push, third, bind, Except.bind]
    · cases on : flags.witness <;>
        simp [none, active, lock, verifyPayToScriptHash, push, third, bind, Except.bind]
  | cons last _ =>
  dsimp only
  cases good : castToBool last <;> rcases clear with off | ⟨rfl, inner⟩
  · simp [off, active, lock, verifyPayToScriptHash, push, third, good, bind, Except.bind]
  · cases on : flags.witness <;>
      simp [none, active, lock, verifyPayToScriptHash, push, third, good, bind, Except.bind]
  · simp [off, active, lock, verifyPayToScriptHash, push, third, good, bind, Except.bind]
  · cases on : flags.witness <;>
      simp [none, active, lock, verifyPayToScriptHash, push, third, good, inner, on, bind,
        Except.bind]

/-- The same for the check of one input of a transaction. -/
theorem redeemed_check (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = .some input) (spent : coins[i]? = .some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (one : sig.length ≤ 10000) (push : isPushOnly sig = true) (active : flags.p2sh = true)
    (lock : isPayToScriptHash pk = true)
    (plain : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        sig [] = .ok (redeem :: rest) → witnessProgram? redeem = none) (some : List UInt8) :
    Redeemed ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none,
        some⟩ pk
      (evalList ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none
        none, some⟩ [sig] []) ↔ scriptCheck flags coins i tx = true := by
  rw [redeemed_iff one push active lock plain, scriptCheck_eq flags ordered selected spent, left,
    right]
  cases verifyScript flags ⟨coins.map Coin.output, i, tx⟩ sig pk (tx.inputWitness i) with
  | error e => simp [spendVerdict]
  | ok u => simp [spendVerdict]

end BtcLean.Impl.ISA.Loop
