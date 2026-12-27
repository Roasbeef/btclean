import BtcLean.Impl.ISA.X86.LoopLaterExit
import BtcLean.Impl.ISA.X86.LoopProgramSupply

/-!
  # Execute agrees with Script on witness programs of later versions on x86-64

  The output script is a witness program with a version from 1 to 16 that is no Taproot
  spend. Such a program starts no script, so everyone can spend the output, whatever the
  witness is.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need n i count room : Nat} {w : Turn}
  {link prog wit : Word} {s : State} {program : List UInt8}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- There is a bound for the copies of all stacks. -/
theorem copy_bound (H : GoHeap) : ∃ c, ∀ n ≤ 1000, H.charge (24 * n) ≤ c :=
  ⟨(Finset.range 1001).sup fun n => H.charge (24 * n), fun n le =>
    Finset.le_sup (f := fun n => H.charge (24 * n)) (Finset.mem_range.mpr (by omega))⟩

/-- The script leaves the program on top of its version. -/
theorem later_leaves {ctx : Script.Context} {pk : List UInt8}
    (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0) :
    (Interpreter.run { ctx with script := pk } pk (.initial [] 0)).map (·.stack) =
      .ok [program, [UInt8.ofNat n]] := by
  have left := evalList_later (ctx := ctx) (stack := []) found later (by decide)
  rw [evalList] at left
  cases result : Interpreter.run { ctx with script := pk } pk (.initial [] 0) with
  | error e => rw [result] at left; cases left
  | ok st =>
    rw [result] at left
    exact left

/-- btcd's Execute agrees with the Script rule on every spend of an output with a witness
program of a later version. The witness is arbitrary. The engine holds the signature cache `sc`, and
CheckSignature meets its contract for the caches that `C` allows. -/
theorem execute_later_spend (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ctx pl S base need f 0 False sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (n, program))
    (U : Unstarted flags n program false) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterBudget H ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (h : Called ((programJob p H flags ctx pl S F (need + 248) 0 False sc C).script S 1) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap))
    (witness : List (List UInt8)) :
    Served p lib (Returned (programJob p H flags ctx pl S F (need + 248) 0 False sc C) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 witness = .ok ()) s) s := by
  have facts : ProgramInputs p ctx pl S w.I s.mem 0 False sc C :=
    ProgramInputs.whole h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have deep : 2200 + f.stack ≤ need := (P .base pl [] nofun rfl (by simp)).deep
  obtain ⟨shape, small, low, high⟩ := later_shape found U.1
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [none]
      exact Spend.parses_nil
    · exact later_parses found U.1
  obtain ⟨c, copy⟩ := copy_bound H
  have N := program_turns (hashed := False) (flags := flags) (ctx := ctx) (F := F) (mark := 0)
    (sc := sc) (C := C) r two tap rows deep parsed
  have Q := exit_needs (hashed := False) (mark := 0) (sc := sc) (C := C) (F := F)
    (script := (S 1).1)
    (pl' := { pl with index := 1 }) r calls P more copy rfl (.inl ⟨rfl, two, rfl⟩)
  have first := h.ready
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, shape]
    exact Nat.succ_pos _
  rw [none, propext (later_native_rule found U active)]
  refine (execute_over (j := (programJob p H flags ctx pl S F (need + 248) 0 False sc C).script S 1)
    (N.script 1).toTurnCode (fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts]))
    N.version top h .none fun u round away => later_runs (nested := false)
      (program_stepsBy r wires sums user P more nofun nofun rfl ?_ ⟨?_, ?_⟩ checks)
      (N.script 1).toEndNeeds
      Q.check Q.tools (by change 232 + f.stack ≤ need + 248 ∧ 440 + f.stack ≤ need + 248; omega)
      (A.steady first.holds.engine.read.1 (fun x mem => ⟨mem, away x (first.frame.off x mem)⟩)
        (area_still first.holds away (pl.vm + 384, 32) (.tail _ (.tail _ (.head _))))) U
      ⟨small, high⟩ ?_ round inside top (.inl ⟨rfl, two, rfl⟩)
      (fun _ _ h => h.whole.inputs.spend.mark) (by decide) rich).mono
    fun t done => ⟨done.run, done.verdict, done.spent⟩
  · rw [shape, List.length_cons, List.length_cons]
    omega
  · change pl.count < 2 ^ 63
    omega
  · change (pl.table + word (24 * 1)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · rw [fresh.1, fresh.2]
    exact later_leaves found U.1

/-- btcd's Execute agrees with the consensus rule on the input `k` of the transaction, which
spends the coin `coin`. The witness is arbitrary. The engine holds the signature cache `sc`, and
CheckSignature meets its contract for the caches that `C` allows. -/
theorem execute_later_acceptsBy {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f 0 False sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (n, program))
    (U : Unstarted flags n program false) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterBudget H ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 0 False sc C).script S 1) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 0 False sc C) w link (scriptCheck flags coins k tx = true) s) s := by
  rw [propext (scriptCheck_iff ordered selected spent left right)]
  exact execute_later_spend r calls wires sums two tap rows P more none found U active fresh top
    rich A h checks (tx.inputWitness k)

/-- btcd's Execute agrees with the consensus rule on the input `k` of the transaction, which
spends the coin `coin`. The witness is arbitrary. -/
theorem execute_later_accepts {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f 0 False)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (n, program))
    (U : Unstarted flags n program false) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterBudget H ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 0 False).script S 1) w link s) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 0 False) w link (scriptCheck flags coins k tx = true) s) s :=
  execute_later_acceptsBy r calls wires sums two tap rows P more ordered selected spent left right
    none found U active fresh top rich A h
    fun K heap _ => (r.signing K heap).checks

end BtcLean.Impl.ISA.X86.Loop
