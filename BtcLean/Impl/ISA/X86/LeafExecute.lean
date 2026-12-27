import BtcLean.Impl.ISA.X86.LeafSupply
import BtcLean.Impl.ISA.X86.LoopLeafRun
import BtcLean.Impl.ISA.X86.LoopStepsNeed

/-!
  # btcd's Execute for a spend by a tapscript on x86-64

  This module puts the proofs of all opcodes, of the loop and of verifyWitnessProgram together.
  The result covers every tapscript that btcd runs: the control block commits to it, its leaf
  version is 0xc0, it parses, and it has no OP_SUCCESS opcode.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.SigAdd (addCost)
open BtcLean.Script
open BtcLean.Script.Taproot (annex?)

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F i need call extra most room : Nat}
  {w : Turn} {link prog wit : Word} {s : State} {key control script : List UInt8}
  {inputs : List (List UInt8)} {items : List Item} {R : Rates} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- btcd's Execute agrees with the Script rule on every spend of a Taproot output by a
tapscript. The rates `R` bound the heap for the tapscript, and `F` bounds the heap for one byte of
the output script. The engine holds the signature cache `sc`, and the ECDSA check meets its
contract for the caches that `C` allows. -/
theorem execute_leaf_spend (r : Runtime p lib H f) (grows : PayToHash.Grows p lib H f.stack)
    (zero : ¬p.readable 0) (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ∀ obj new text size, Prices (leafJob ((leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S R.base need R.grow R.sign sc C).script S 1) obj
      ctx (items.map Item.bytes).reverse most new text size script) f)
    (P1 : Prices ((leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S base need R.grow R.sign sc C).script S 1) f)
    (check : ∀ pos, Taproot.checkCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩
        (annex? (items.map Item.bytes).reverse) + H.charge 1 ≤ R.base + R.sign ∧
      H.charge 24 + (Taproot.checkCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩
        (annex? (items.map Item.bytes).reverse) + H.charge 9) ≤ R.base + R.sign)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (cheap : (∀ n ≤ 29, R.base + (H.charge n + H.charge 24) ≤ R.fee) ∧ R.fee ≤ F)
    (least : 16 ≤ f.stack) (native : flags.witness = true ∧ flags.taproot = true)
    (empty : (S 0).1 = []) (found : (S 1).1 = versionOneScript key)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top)
    (T : LeafSpend (((leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S F (need + 248) R.grow R.sign sc C).script S 1
      ).pay R.fee) lib w ctx i prog wit key control script inputs items room call most extra
      f.stack s.mem)
    (h : Called ((leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S F (need + 248) R.grow R.sign sc C).script S 1) w
      link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S F (need + 248) R.grow R.sign sc C) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s) s := by
  have facts : LeafInputs p lib H f.stack call extra most ctx
      (annex? (items.map Item.bytes).reverse) pl S w.I s.mem sc C := LeafInputs.whole h.ready.extra
  have user := facts.toTapInputs.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have deep : 2200 + f.stack ≤ need := P1.deep
  have le : R.base ≤ R.fee := (Nat.le_add_right _ _).trans (cheap.1 0 (by decide))
  refine execute_leaf (j := leafRun p lib H f.stack call extra most flags ctx
      (annex? (items.map Item.bytes).reverse) pl S F (need + 248) R.grow R.sign sc C) (d := f.stack)
      (k := f.stack) two
    (steps_needBy (j := (leafRun p lib H f.stack call extra most flags ctx
        (annex? (items.map Item.bytes).reverse) pl S base need R.grow R.sign sc C).script S 1)
      (fun _ _ h => h.whole.inputs.image) (fun _ _ h => h.whole.inputs.spend) r user P1
      nofun nofun rfl ⟨?_, ?_⟩ more (fun _ _ h => h.whole.inputs.allowed)
      fun K heap h => checks K heap h.whole.inputs.allowed) {
      code := fun _ _ h => h.whole.inputs.image.step
      loop := fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts])
      clear := fun _ _ h => h.whole.inputs.image.clear r
      error := fun _ _ h => h.whole.inputs.image.error r
      deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
      few := by change pl.count < 2 ^ 61; omega
      version := fun _ _ h => h.whole.inputs.spend.version
      entry := fun _ _ h => h.whole.inputs.entry
      parsed := ?_
      base := ⟨rfl, tap⟩
      rows := rows }
    (fun _ _ h => h.whole.inputs.image.final r)
    cheap.2 (leaf_needs r grows zero (P 0 0 0 0).cached le ⟨by omega, by omega⟩)
    (fun obj new text size _ => leaf_steps r user zero (P obj new text size) check cheap.1
      (by omega) ⟨least, by omega⟩)
    (fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts]))
    (fun _ _ h => h.whole.inputs.spend.mark) ⟨rfl, native⟩ empty found T leaf_headless fresh top
    (by
      change 232 + f.stack ≤ need + 248 ∧ 296 ≤ need + 248
      omega) h
  · change pl.count < 2 ^ 63
    omega
  · change (pl.table + Tokenizer.word (24 * 1)).toNat % 8 = 0
    rw [BitVec.toNat_add, Tokenizer.word, BitVec.toNat_ofNat]
    omega
  · change ∀ k < pl.count, Spend.Parses (S k).1
    intro k lt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [empty]
      exact Spend.parses_nil
    · obtain ⟨rest, left⟩ := evalList_key (flags := flags) (spend := ctx) (text := [])
        T.tree.size
      rw [← found, evalList] at left
      split at left
      · cases left
      · rename_i run
        exact Spend.parses_of_run run

end BtcLean.Impl.ISA.X86.WitnessTree
