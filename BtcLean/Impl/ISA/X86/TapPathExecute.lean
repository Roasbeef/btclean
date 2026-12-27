import BtcLean.Impl.ISA.X86.LoopStepsNeed
import BtcLean.Impl.ISA.X86.TapPathJob
import BtcLean.Impl.ISA.X86.TapPathLoop

/-!
  # btcd's Execute for a Taproot output on x86-64

  This is the end result for a version-one program of 32 bytes if verifyWitnessProgram decides
  the spend. No opcode proof is assumed. The assumptions are the program in memory, the engine
  with its transaction, its two scripts and the witness, the contracts of the library, and enough
  stack and heap.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F i need tall price room : Nat} {w : Turn}
  {link : Word} {s : State} {prog wit : Word} {key : List UInt8} {items : List Item} {V : Prop}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- btcd's Execute agrees with the Script rule on every spend of a Taproot output that
verifyWitnessProgram decides. -/
theorem execute_tap_spend (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
    pl.rows = 1003) (P : Prices ((tapJob p H flags ctx pl S base need sc C).script S 1) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (native : flags.witness = true) (active : flags.taproot = true) (empty : (S 0).1 = [])
    (found : (S 1).1 = versionOneScript key) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top) (deep : 40 ≤ tall ∧ tall ≤ need + 248)
    (rich : tapBudget H base price ≤ w.spare)
    (G : TapGiven p lib H pl.vm i prog wit key items tall room base price V w.I s.mem)
    (rule : verifyTaproot flags ctx (items.map Item.bytes).reverse key = .ok () ↔ V)
    (h : Called ((tapJob p H flags ctx pl S F (need + 248) sc C).script S 1) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (tapJob p H flags ctx pl S F (need + 248) sc C) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : TapInputs p ctx pl S w.I s.mem sc C := h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have least : 2200 + f.stack ≤ need := P.deep
  refine execute_tap (j := tapJob p H flags ctx pl S F (need + 248) sc C) (d := f.stack)
    (k := f.stack)
    (low := base) two
    (steps_needBy (j := (tapJob p H flags ctx pl S base need sc C).script S 1)
      (fun _ _ h => h.inputs.image) (fun _ _ h => h.inputs.spend) r user P nofun nofun rfl
      ⟨?_, ?_⟩ more (fun _ _ h => h.inputs.allowed)
      fun K heap h => checks K heap h.inputs.allowed) {
      code := fun _ _ h => h.inputs.image.step
      loop := fun _ _ h => h.inputs.image.text (by simp [loopTexts])
      clear := fun _ _ h => h.inputs.image.clear r
      error := fun _ _ h => h.inputs.image.error r
      deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
      few := by change pl.count < 2 ^ 61; omega
      version := fun _ _ h => h.inputs.spend.version
      entry := fun _ _ h => h.inputs.entry
      parsed := ?_
      base := ⟨rfl, tap⟩
      rows := rows }
    (fun _ _ h => h.inputs.image.final r) (fun _ _ h => h.code)
    (fun _ _ h => h.inputs.image.text (by simp [loopTexts])) (fun _ _ h => h.inputs.spend.mark)
    native active ⟨rfl, rfl⟩ empty found G rule fresh top
    (by
      change 232 + f.stack ≤ need + 248 ∧ 296 ≤ need + 248 ∧ 40 ≤ tall ∧ tall ≤ need + 248
      omega) rich h
  · change pl.count < 2 ^ 63
    omega
  · change (pl.table + word (24 * 1)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · change ∀ k < pl.count, Spend.Parses (S k).1
    intro k lt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [empty]
      exact Spend.parses_nil
    · obtain ⟨rest, left⟩ := evalList_key (flags := flags) (spend := ctx) (text := []) G.size
      rw [← found, evalList] at left
      split at left
      · cases left
      · rename_i run
        exact Spend.parses_of_run run

/-- btcd's Execute agrees with the consensus rule on the input `i` of the transaction, which
spends the Taproot coin `coin`. -/
theorem execute_tap_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : Prices
      ((tapJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S base need sc C).script S 1) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (native : flags.witness = true) (active : flags.taproot = true)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) (empty : (S 0).1 = [])
    (found : (S 1).1 = versionOneScript key) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top) (deep : 40 ≤ tall ∧ tall ≤ need + 248)
    (rich : tapBudget H base price ≤ w.spare)
    (G : TapGiven p lib H pl.vm i prog wit key items tall room base price V w.I s.mem)
    (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (items.map Item.bytes).reverse
      key = .ok () ↔ V)
    (h : Called
      ((tapJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248) sc C).script S 1) w
      link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned
      (tapJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248) sc C) w link
      (scriptCheck flags coins i tx = true) s) s := by
  have done := execute_tap_spend r two tap rows P more native active empty found fresh top deep rich
    G rule h checks
  have same := check_iff_verify (flags := flags) ordered selected spent
  rw [← left, ← right, witness] at same
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.X86.WitnessTap
