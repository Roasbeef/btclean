import BtcLean.Impl.ISA.X86.EngineLongSupplies
import BtcLean.Impl.ISA.X86.LeafEngine

/-!
  # What Execute needs for a spend that runs a tapscript on x86-64

  Some spends of a Taproot output have the verdict before any script runs. For the others the
  supplies depend on the tapscript, because its leaf hash is a part of each signature message.

  Checked claims:
  * The supplies depend only on the inputs of Execute.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.WitnessTree
open BtcLean.Script (witnessSerializedSize)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

/-- If the spend with the witness `witness` of the output with the key `key` runs a tapscript, then
Execute has the supplies for this script with some rates, and `spare` bytes of the heap are enough.
If the script starts with more than 1,000 items, then the runtime can also move the table of the
main stack. -/
def TapscriptSupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need call extra most spare : Nat)
    (key : List UInt8) (witness : List (List UInt8)) : Prop :=
  ∀ control script inputs, (stripAnnex witness).reverse = control :: script :: inputs →
    earlyVerdict key control script = none → ∃ R : Rates,
      LeafSupplies p lib H a f I m body base F need call extra most R (annex? witness) script ∧
        witnessSerializedSize witness + 50 < 2 ^ 31 ∧
          engineBudget H R call extra control inputs.length script.length
              (witnessSerializedSize witness + 50) ≤ spare ∧
            (1000 < inputs.length → ∃ copy,
              LongSupplies p lib H f.stack (inputs.length + 1) copy ∧
                engineBudget H R call extra control inputs.length script.length
                  (witnessSerializedSize witness + 50) + copy ≤ spare)

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {f : Fees}
  {I J : Word → Prop} {m heap : Memory} {body : TxBody} {base F need call extra most spare : Nat}
  {key script : List UInt8} {witness : List (List UInt8)} {annex : Option (List UInt8)}
  {R : Rates}

/-- The supplies for a tapscript depend only on the inputs. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTree.LeafSupplies.steady
    (g : LeafSupplies p lib H a f I m body base F need call extra most R annex script)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    LeafSupplies p lib H a f J heap body base F need call extra most R annex script :=
  { g with
    image := g.image.steady same
    between := g.between.steady same
    code := g.code.steady same
    build := g.build.steady same
    tree := g.tree.steady same
    scan := g.scan.steady same
    tools := ⟨g.tools.build.steady same, fun t mem => (g.tools.texts t mem).steady same⟩
    add := g.add.steady same }

/-- So do the supplies for every witness. -/
theorem TapscriptSupplies.steady
    (g : TapscriptSupplies p lib H a f I m body base F need call extra most spare key witness)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    TapscriptSupplies p lib H a f J heap body base F need call extra most spare key witness :=
  fun control script inputs split early =>
    (g control script inputs split early).imp fun _ => And.imp_left (·.steady same)

end BtcLean.Impl.ISA.X86.NewEngine
