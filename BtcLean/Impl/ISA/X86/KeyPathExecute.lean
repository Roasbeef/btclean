import BtcLean.Impl.ISA.X86.KeyPathJob
import BtcLean.Impl.ISA.X86.KeyPathLoop
import BtcLean.Impl.ISA.X86.LoopStepsNeed

/-!
  # btcd's Execute for the key path of Taproot on x86-64

  This is the end result for a version-one program of 32 bytes whose witness has one signature,
  and possibly an annex. No opcode proof is assumed. The assumptions are the program in memory,
  the engine with its transaction, its two scripts and the witness, the contracts of the library,
  and enough stack and heap.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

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
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need fee most : Nat} {w : Turn}
  {link : Word} {s : State} {room : Nat} {prog wit : Word} {key sig : List UInt8}
  {items : List Item}

/-- btcd's Execute agrees with the Script rule on every spend by the key path of Taproot. -/
theorem execute_key_spend (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0)
    (P : Prices ((keyJob p lib H flags ctx pl S f.stack fee most base need).script S 1) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (least : 16 ≤ f.stack)
    (native : flags.witness = true) (active : flags.taproot = true) (empty : (S 0).1 = [])
    (found : (S 1).1 = versionOneScript key) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top) (rich : keyBudget H fee base items ≤ w.spare)
    (G : KeyGiven p pl.vm ctx prog wit key sig items room most w.I s.mem)
    (h : Called ((keyJob p lib H flags ctx pl S f.stack fee most F (need + 248)).script S 1) w
      link s) :
    Served p lib (Returned (keyJob p lib H flags ctx pl S f.stack fee most F (need + 248)) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : KeyInputs p lib H ctx pl S f.stack fee most w.I s.mem := h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have deep : 2200 + f.stack ≤ need := P.deep
  refine execute_key (j := keyJob p lib H flags ctx pl S f.stack fee most F (need + 248))
    (d := f.stack) (k := f.stack) (d' := f.stack + 8) (e := f.stack) (low := base) two
    (steps_need (j := (keyJob p lib H flags ctx pl S f.stack fee most base need).script S 1)
      (fun _ _ h => h.inputs.image) (fun _ _ h => h.inputs.spend) r user P nofun nofun rfl
      ⟨?_, ?_⟩ more) {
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
    (fun _ _ h => h.inputs.image.final r)
    ⟨fun _ _ h => h.code, fun _ _ h => h.spend, fun _ _ h => h.tools, P.cached, least,
      by change f.stack + 1104 ≤ need + 248; omega⟩
    (fun _ _ h => h.inputs.image.text (by simp [loopTexts])) (fun _ _ h => h.inputs.spend.mark)
    native active ⟨rfl, rfl⟩ empty found G fresh top
    (by change 232 + f.stack ≤ need + 248 ∧ 296 ≤ need + 248; omega) rich h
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
spends the coin `coin` by the key path. -/
theorem execute_key_accepts {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
    (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0)
    (P : Prices ((keyJob p lib H flags ⟨coins.map Coin.output, i, tx⟩ pl S f.stack fee most base
      need).script S 1) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (least : 16 ≤ f.stack)
    (native : flags.witness = true) (active : flags.taproot = true)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) (empty : (S 0).1 = [])
    (found : (S 1).1 = versionOneScript key) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top) (rich : keyBudget H fee base items ≤ w.spare)
    (G : KeyGiven p pl.vm ⟨coins.map Coin.output, i, tx⟩ prog wit key sig items room most w.I
      s.mem)
    (h : Called ((keyJob p lib H flags ⟨coins.map Coin.output, i, tx⟩ pl S f.stack fee most F
      (need + 248)).script S 1) w link s) :
    Served p lib (Returned (keyJob p lib H flags ⟨coins.map Coin.output, i, tx⟩ pl S f.stack fee
      most F (need + 248)) w link (scriptCheck flags coins i tx = true) s) s := by
  have done := execute_key_spend r two tap P more least native active empty found fresh top rich G h
  have same := check_iff_verify (flags := flags) ordered selected spent
  rw [← left, ← right, witness] at same
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.X86.WitnessKeyPath
