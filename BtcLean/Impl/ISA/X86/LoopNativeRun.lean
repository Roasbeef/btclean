import BtcLean.Impl.ISA.X86.LoopNative
import BtcLean.Impl.ISA.X86.LoopProgramCalls
import BtcLean.Impl.ISA.X86.LoopProgramJob
import BtcLean.Impl.ISA.X86.LoopStepsNeed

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
  {s : State} {i room : Nat} {prog wit : Word} {program : List UInt8} {items : List Item}

/-- The prices of all scripts of the spend `ctx`. -/
def ProgramPrices (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (base need : Nat) (f : Fees) : Prop :=
  ∀ (version : SigVersion) (pl' : Place) script, version ≠ .tapscript → pl'.vm = pl.vm →
    script.length ≤ 10000 → Prices ((programJob p H flags ctx pl S base need).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl') f

/-- Step does what the Script rule says in every script of the spend. -/
theorem program_steps {version : SigVersion} {pl' : Place} {script : List UInt8}
    (r : Runtime p lib H f) (wires : WireCalls p lib H f.stack f.wire)
    (sums : ShaCalls p lib H f.stack f.wire) (user : Canonical p)
    (P : ProgramPrices p H flags ctx pl S base need f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (ecdsa : version ≠ .tapscript)
    (vm : pl'.vm = pl.vm) (short : script.length ≤ 10000)
    (list : pl'.count < 2 ^ 63 ∧ (pl'.table + word (24 * pl'.index)).toNat % 8 = 0) :
    StepNeeds ((programJob p H flags ctx pl S F (need + 248)).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl') lib f.stack :=
  steps_need (j := (programJob p H flags ctx pl S base need).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl')
    (fun _ _ h => h.inputs.image) (fun _ _ h => vm ▸ h.inputs.spend) r user
    (P version pl' script ecdsa vm short) ecdsa
    (fun _ => ⟨fun _ _ h => h.digest, fun _ _ h => vm ▸ h.given, wires, sums⟩) rfl list more

/-- The loop has everything it needs for the spend `ctx`. -/
theorem program_needs (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (user : Canonical p) (P : ProgramPrices p H flags ctx pl S base need f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (two : pl.count = 2) :
    ProgramNeeds ((programJob p H flags ctx pl S F (need + 248)).script S 1) lib f.stack f.stack
      f.stack f.hash f.stack f.hash (2 * F) c := by
  have first := P .base pl [] nofun rfl (by simp)
  have deep : 2200 + f.stack ≤ need := first.deep
  have le : base ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  have small (n : Nat) (le' : n ≤ 128) : 4 * H.charge 24 + H.charge 1 + H.charge n ≤ base :=
    first.small n le'
  have digest : H.charge 32 + H.charge 20 + f.hash ≤ base := first.digest
  have even (table : Word) (k : Nat) (h : table.toNat % 8 = 0) :
      (table + word (24 * k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact {
    check := fun _ _ h => h.inputs.image.final r
    tools := fun _ _ h => {
      image := h.image
      code := h.verify.codes _ (by simp [programCodes])
      calls := {
        makes := (r.signing (fun _ => False) fun _ => 0).makes
        slices := (r.signing (fun _ => False) fun _ => 0).slices
        compares := (r.signing (fun _ => False) fun _ => 0).compares
        boxes := (r.signing (fun _ => False) fun _ => 0).boxes
        concats := r.joins
        grows := calls.scripts
        hashes := r.hash160 }
      error := h.inputs.image.error r
      needs := h.inputs.image.stack r
      pay := h.verify.pay calls
      sha := r.sums
      shaCode := h.verify.codes _ (by simp [programCodes]) }
    prices := {
      script := by
        have := small 3 (by decide)
        change H.charge 3 + H.charge 24 + H.charge 32 ≤ 2 * F
        omega
      message := fun n le' => by
        have := small n le'
        change H.charge n + H.charge 24 ≤ 2 * F
        omega
      stack := copy }
    deep := by
      change 232 + f.stack ≤ need + 248 ∧ 744 + f.stack ≤ need + 248 ∧
        392 + f.stack ≤ need + 248
      omega
    mark := fun _ _ h => h.inputs.spend.mark
    steps := fun table text room script lined short =>
      program_steps (version := .witnessV0) r wires sums user P more nofun rfl short
        ⟨by change pl.count + 1 < 2 ^ 63; omega, even _ _ lined⟩ }

/-- btcd's Execute agrees with the Script rule on every spend of an output with a
version-zero witness program. -/
theorem execute_native_spend (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0) (P : ProgramPrices p H flags ctx pl S base need f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (none : (S 0).1 = [])
    (found : witnessProgram? (S 1).1 = some (0, program)) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ w.spare)
    (A : ProgramAt ((programJob p H flags ctx pl S F (need + 248)).script S 1) w i prog program
      wit items room 2 s.mem)
    (h : Called ((programJob p H flags ctx pl S F (need + 248)).script S 1) w link s) :
    Served p lib (Returned (programJob p H flags ctx pl S F (need + 248)) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : ProgramInputs p ctx pl S w.I s.mem := h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have deep : 2200 + f.stack ≤ need := (P .base pl [] nofun rfl (by simp)).deep
  obtain ⟨shape, low, high⟩ := program_shape found
  refine (execute_native (j := programJob p H flags ctx pl S F (need + 248)) (d := f.stack)
    (k := f.stack) two (program_steps r wires sums user P more nofun rfl ?_ ⟨?_, ?_⟩) {
      code := fun _ _ h => h.inputs.image.step
      loop := fun _ _ h => h.inputs.image.text (by simp [loopTexts])
      clear := fun _ _ h => h.inputs.image.clear r
      error := fun _ _ h => h.inputs.image.error r
      deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
      few := by change pl.count < 2 ^ 61; omega
      version := fun _ _ h => h.inputs.spend.version
      entry := fun _ _ h => h.inputs.entry
      parsed := ?_
      base := ⟨rfl, tap⟩ }
    (program_needs r calls wires sums user P more copy two)
    (fun _ _ h => h.inputs.image.text (by simp [loopTexts])) found A fresh top rich h).mono
    fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  · rw [shape, List.length_cons, List.length_cons]
    omega
  · change pl.count < 2 ^ 63
    omega
  · change (pl.table + word (24 * 1)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · change ∀ k < pl.count, Spend.Parses (S k).1
    intro k lt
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
  rw [none, native_rule found active []]
  unfold ProgramRule TopTrue segwit
  simp [programJob]

/-- btcd's Execute agrees with the consensus rule on the input `i` of the transaction, which
spends the coin `coin`. -/
theorem execute_native_accepts {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (two : pl.count = 2) (tap : pl.tap = 0)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f)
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
    (A : ProgramAt ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248)).script S 1) w i prog program wit items room 2 s.mem)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248)).script S 1) w link s) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248)) w link (scriptCheck flags coins k tx = true) s) s := by
  have done := execute_native_spend r calls wires sums two tap P more copy none found active fresh
    top rich A h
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
