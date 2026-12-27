import BtcLean.Impl.ISA.X86.LoopNative
import BtcLean.Impl.ISA.X86.LoopProgramSupply

/-!
  # btcd's Execute for P2WPKH and P2WSH outputs on x86-64

  This is the end result for outputs with a version-zero witness program. The witness script
  is any script, and every opcode is covered. No opcode proof is assumed. The assumptions are
  the program in memory, the engine with its transaction, its two scripts and the witness,
  the contracts of the library, and enough stack and heap.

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
  {s : State} {i room : Nat} {prog wit mark : Word} {program : List UInt8} {items : List Item}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- btcd's Execute agrees with the Script rule on every spend of an output with a
version-zero witness program. The engine holds the signature cache `sc`, and CheckSignature meets
its contract for the caches that `C` allows. Without a cache that contract comes from the
runtime. -/
theorem execute_native_spend (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003) (P : ProgramPrices p H flags ctx
      pl S base need f (sc := sc) (C := C))
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (0, program)) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ w.spare)
    (A : ProgramGiven ((programJob p H flags ctx pl S F (need + 248) (sc := sc) (C := C)).script S
      1) lib w i prog program wit items room 2 f.stack c s.mem)
    (h : Called ((programJob p H flags ctx pl S F (need + 248) (sc := sc) (C := C)).script S 1) w
      link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ctx pl S F (need + 248) (sc := sc) (C := C)) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : ProgramInputs p ctx pl S w.I s.mem 0 True sc C :=
    ProgramInputs.whole h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have deep : 2200 + f.stack ≤ need := (P .base pl [] nofun rfl (by simp)).deep
  obtain ⟨shape, low, high⟩ := program_shape found
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [none]
      exact Spend.parses_nil
    · have left := evalList_program (ctx := ⟨flags, .base, ctx.signatureChecker .none .none, []⟩)
        (stack := []) found (by decide)
      rw [evalList] at left
      split at left
      · cases left
      · rename_i run
        exact Spend.parses_of_run run
  refine (execute_native (j := programJob p H flags ctx pl S F (need + 248) 0 True sc C)
    (d := f.stack) (k := f.stack) two
    (program_stepsBy r wires sums user P more nofun nofun rfl ?_ ⟨?_, ?_⟩ checks)
    (program_turns r two tap rows deep parsed)
    (program_needsBy r calls wires sums user P trivial more copy rfl (.inl ⟨rfl, two, rfl⟩) checks)
    (fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts])) found A program_headless fresh
    top rich h).mono fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  · rw [shape, List.length_cons, List.length_cons]
    omega
  · change pl.count < 2 ^ 63
    omega
  · change (pl.table + word (24 * 1)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [none, native_rule found active []]
  unfold ProgramRule TopTrue segwit
  simp [programJob]

/-- btcd's Execute agrees with the consensus rule on the input `i` of the transaction, which
spends the coin `coin`, with the signature cache `sc` as in `execute_native_spend`. -/
theorem execute_native_accepts {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f (sc := sc)
      (C := C))
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness k = (items.map Item.bytes).reverse) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (0, program)) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ w.spare)
    (A : ProgramGiven ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) (sc := sc) (C := C)).script S 1) lib w i prog program wit items room 2 f.stack c
      s.mem)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) (sc := sc) (C := C)).script S 1) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) (sc := sc) (C := C)) w link (scriptCheck flags coins k tx = true) s) s := by
  have done := execute_native_spend r calls wires sums two tap rows P more copy none found active
    fresh top rich A h checks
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
