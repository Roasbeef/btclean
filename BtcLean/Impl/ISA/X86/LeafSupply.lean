import BtcLean.Impl.ISA.X86.LeafInputs
import BtcLean.Impl.ISA.X86.LeafNeeds
import BtcLean.Impl.ISA.X86.LeafRates
import BtcLean.Impl.ISA.X86.LoopLeafJob
import BtcLean.Impl.ISA.X86.TapPlugged

/-!
  # What the script loop needs for a tapscript on x86-64

  The premises of the loop follow from the fixed facts about the memory, from the contracts of
  the runtime and from the bounds for one opcode.

  Checked claims:
  * Step does what the Script rule says in the tapscript.
  * verifyWitnessProgram has everything it needs to start the tapscript.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.SigAdd (addCost)
open BtcLean.Script (SpendContext tapleafHash)
open BtcLean.Script.Taproot (annex?)

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {F need call extra most size : Nat}
  {R : Rates} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
  {witness : List (List UInt8)} {script : List UInt8} {obj new text : Word}

/-- Step does what the Script rule says in the tapscript. -/
theorem leaf_steps (r : Runtime p lib H f) (user : Canonical p) (zero : ¬p.readable 0)
    (P : Prices (leafJob ((leafRun p lib H f.stack call extra most flags ctx (annex? witness) pl S
      R.base need R.grow R.sign sc C).script S 1) obj ctx witness most new text size script) f)
    (check : ∀ pos, Taproot.checkCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩ (annex? witness) +
        H.charge 1 ≤ R.base + R.sign ∧
      H.charge 24 + (Taproot.checkCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩ (annex? witness) +
        H.charge 9) ≤ R.base + R.sign)
    (more : ∀ n ≤ 29, R.base + (H.charge n + H.charge 24) ≤ R.fee) (few : pl.count < 2 ^ 60)
    (deep : 16 ≤ f.stack ∧ 1664 + f.stack ≤ need) :
    StepNeeds (leafJob (((leafRun p lib H f.stack call extra most flags ctx (annex? witness) pl S
      F (need + 248) R.grow R.sign sc C).script S 1).pay R.fee) obj ctx witness most new text size
      script) lib f.stack :=
  tap_steps (j := leafJob ((leafRun p lib H f.stack call extra most flags ctx (annex? witness) pl S
      R.base need R.grow R.sign sc C).script S 1) obj ctx witness most new text size script)
    (fun _ _ h => h.1.whole.inputs.image) (fun _ _ h => h.1.whole.inputs.spend) r user P {
      tap := rfl
      checker := rfl
      image := fun _ _ h => h.1.whole.inputs.image.signing
      add := fun _ _ h => h.1.whole.add
      pop := fun _ _ h => h.1.whole.inputs.image.pop r
      push := fun _ _ h => h.1.whole.inputs.image.push r
      tools := fun _ _ h => h.1.whole.tools
      signs := fun _ _ h => h.2.2
      cache := fun _ heap h =>
        (congrArg (SigCache.TapCache p lib H (f.stack + 128) most call _ heap)
          h.1.whole.inputs.spend.cache).mpr h.1.whole.schnorr
      makes := (r.signing (fun _ => False) fun _ => 0).makes
      deep := by
        change 1272 + f.stack ≤ need ∧ 16 ≤ f.stack ∧ 1664 + f.stack ≤ need
        omega
      zero := zero
      empty := by
        have one := P.small 1 (by decide)
        have nine := P.small 9 (by decide)
        change _ ≤ R.base at one nine
        change H.charge 24 + H.charge 1 ≤ R.base ∧ 2 * H.charge 24 + H.charge 9 ≤ R.base
        change 4 * H.charge 24 + H.charge 1 + H.charge 1 ≤ _ at one
        change 4 * H.charge 24 + H.charge 1 + H.charge 9 ≤ _ at nine
        omega
      price := check
      cached := P.cached } (by change pl.count + 1 < 2 ^ 63; omega) more

/-- verifyWitnessProgram has everything it needs to start the tapscript. -/
theorem leaf_needs (r : Runtime p lib H f) (grows : PayToHash.Grows p lib H f.stack)
    (zero : ¬p.readable 0) (cached : ∀ m, R.base ≤ H.room m → writerAssert.Cached p H m)
    (le : R.base ≤ R.fee) (deep : 8 ≤ f.stack ∧ 936 + f.stack ≤ need)
    {annex : Option (List UInt8)} :
    LeafNeeds (((leafRun p lib H f.stack call extra most flags ctx annex pl S F (need + 248) R.grow
      R.sign sc C).script S 1).pay R.fee) lib f.stack f.stack (8 + f.stack) f.stack call f.hash most
      extra where
  code _ _ h := h.whole.code
  build _ _ h := h.whole.tools.build
  tree _ _ h := h.whole.tree
  leaf _ _ h := h.whole.leaf
  image _ _ h := h.whole.toTapInputs.image
  error _ _ h := h.whole.inputs.image.error r
  stack _ _ h := h.whole.inputs.image.stack r
  calls := {
    makes := (r.signing (fun _ => False) fun _ => 0).makes
    slices := (r.signing (fun _ => False) fun _ => 0).slices
    compares := (r.signing (fun _ => False) fun _ => 0).compares
    boxes := (r.signing (fun _ => False) fun _ => 0).boxes
    concats := r.joins
    grows := grows
    hashes := r.hash160 }
  cached m room := cached m (le.trans room)
  zero := zero
  deep := by
    change 8 ≤ f.stack ∧ f.stack + 936 ≤ need + 248 ∧ 744 + f.stack ≤ need + 248 ∧
      704 ≤ need + 248 ∧ 568 + f.stack ≤ need + 248
    omega

end BtcLean.Impl.ISA.X86.WitnessTree
