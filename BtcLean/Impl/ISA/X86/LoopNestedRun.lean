import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.X86.LoopNestedEnding
import BtcLean.Impl.ISA.X86.LoopProgramSupply
import BtcLean.Impl.ISA.X86.LoopRedeemSupply
import BtcLean.Impl.ISA.X86.LoopSpendHash

/-!
  # btcd's Execute for a witness program inside P2SH on x86-64

  The output has the P2SH form, and the input script is the canonical push of a redeem
  script with a version-zero witness program. This covers P2SH-P2WPKH and P2SH-P2WSH. The
  witness script is any script, and every opcode is covered. No opcode proof is assumed. The
  assumptions are the program in memory, the engine with its transaction, its two scripts and
  the witness, the contracts of the library, and enough stack and heap. NewEngine rejects each
  other input script for such a redeem script.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need c : Nat} {w : Turn} {link : Word}
  {s : State} {i room : Nat} {prog wit : Word} {program redeem : List UInt8} {items : List Item}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The heap for the redeem script, for the witness script and for the steps around them. -/
def nestedBudget (H : GoHeap) (F c : Nat) : Nat :=
  10543 * F + H.charge 96 + 8 * H.charge 24 + WitnessStart.startCost H (2 * F) c + c

/-- btcd's Execute agrees with the Script rule on every spend of a version-zero witness program
inside P2SH. The engine holds the signature cache `sc`, and CheckSignature meets its contract for
the caches that `C` allows. Without a cache that contract comes from the runtime. -/
theorem execute_nested_spend (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003) (P : ProgramPrices p H flags ctx
      pl S base need f 1 True sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (push : (S 0).1 = pushEncoding redeem)
    (lock : isPayToScriptHash (S 1).1 = true) (found : witnessProgram? redeem = some (0, program))
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : nestedBudget H F c ≤ w.spare)
    (A : ProgramGiven ((programJob p H flags ctx pl S F (need + 248) 1 True sc C).script S 0) lib w
      i prog program wit items room 2 f.stack c s.mem)
    (h : Called ((programJob p H flags ctx pl S F (need + 248) 1 True sc C).script S 0) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ctx pl S F (need + 248) 1 True sc C) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : ProgramInputs p ctx pl S w.I s.mem 1 True sc C :=
    ProgramInputs.whole h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have short : redeem.length ≤ 42 := (Spend.witnessProgram_shape found).1
  have small : redeem.length ≤ 520 := by omega
  have size : (S 0).1.length ≤ 10000 := by
    have := pushEncoding_length_le small
    rw [push]
    omega
  have start : nextIndex S 0 2 = 0 := ite_eq_right fun yes => by
    obtain ⟨op, tail, eq, _⟩ := read_pushEncoding small
    rw [push, eq] at yes
    exact absurd yes.2 (List.cons_ne_nil _ _)
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [push]
      exact Spend.parses_of_isPushOnly (push_only small)
    · exact Spend.parses_of_scriptHash lock
  have N := redeem_needsBy
    (extra := (programJob p H flags ctx pl S F (need + 248) 1 True sc C).extra)
    (steady := (programJob p H flags ctx pl S F (need + 248) 1 True sc C).steady)
    (fun _ _ h => ⟨h.whole.inputs, h.whole.image⟩) r calls.scripts user two tap rows lined
    (fun pl' script => P .base pl' script nofun) more copy parsed size lock checks
  have E := program_ends (i := i) (room := room) (prog := prog) (wit := wit) (items := items) N
    (fun _ _ _ _ => program_needsBy r calls wires sums user P trivial more copy rfl
      (.inr ⟨rfl, rfl, rfl⟩) checks)
    found program_headless fun many => ⟨(A.deep many).grows, (A.deep many).price⟩
  rw [← start] at h
  refine (execute_redeemed (j := programJob p H flags ctx pl S F (need + 248) 1 True sc C) N E
    (spared_header program_headless) (fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts]))
    fresh top ?_ h ?_ (fun stack eq => ?_) A.held.free.header).mono
    fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  · unfold nestedBudget at rich
    change 543 * F + (10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c) +
      H.charge 96 + 4 * H.charge 24 + c ≤ w.spare
    omega
  · exact ⟨A.held.input, A.held.fields, fun many => ⟨(A.deep many).guard, (A.deep many).input⟩⟩
  · rw [push, evalList_push small] at eq
    exact (Except.ok.inj eq).symm
  · rw [push]
    exact nested_iff found lock p2sh active []

/-- btcd's Execute agrees with the consensus rule on the input `k` of the transaction, which
spends the coin `coin`. -/
theorem execute_nested_accepts {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f 1 True sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness k = (items.map Item.bytes).reverse)
    (push : (S 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (S 1).1 = true)
    (found : witnessProgram? redeem = some (0, program)) (p2sh : flags.p2sh = true)
    (active : flags.witness = true) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top) (rich : nestedBudget H F c ≤ w.spare)
    (A : ProgramGiven ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 True sc C).script S 0) lib w i prog program wit items room 2 f.stack c s.mem)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 True sc C).script S 0) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 True sc C) w link (scriptCheck flags coins k tx = true) s) s := by
  have done := execute_nested_spend r calls wires sums two tap rows P more copy push lock found p2sh
    active fresh top rich A h checks
  have same : scriptCheck flags coins k tx = true ↔
      verifyScript flags ⟨coins.map Coin.output, k, tx⟩ (S 0).1 (S 1).1
        (items.map Item.bytes).reverse = .ok () := by
    rw [scriptCheck_eq _ ordered selected spent, ← left, ← right, witness]
    cases verifyScript flags ⟨coins.map Coin.output, k, tx⟩ (S 0).1 (S 1).1
      (items.map Item.bytes).reverse with
    | error e => simp [spendVerdict]
    | ok u => simp [spendVerdict]
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.X86.Loop
