import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.TapPathJob

/-!
  # What the linked program and the runtime provide for a Taproot output on x86-64

  Besides the script loop, a Taproot output needs the code that Step uses after
  a script and verifyWitnessProgram. These facts are about the memory before
  NewEngine runs.

  Checked claims:
  * The stack of one opcode is larger than 2,200 bytes, and with enough heap the
    cache of the type assertion is valid.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.NewEngine (Supplies)
open BtcLean.Script (SpendContext)

/-- What the linked program and the runtime provide for Execute on a Taproot output, apart from
the parts of the witness check. -/
structure TapSupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need : Nat) : Prop extends
    Supplies p lib H a f I m body base F need where
  /-- The code and the constants that Step uses between two scripts. -/
  between : PayToHash.Image p I m
  /-- The code of verifyWitnessProgram. -/
  code : Linked p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)

/-- The bounds of one opcode hold for the witness check as well. -/
theorem TapSupplies.bounds {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {f : Fees}
    {I : Word → Prop} {m : Memory} {ctx : SpendContext} {base F need : Nat}
    (g : TapSupplies p lib H a f I m ctx.tx.body base F need) (flags : Script.Flags) :
    2200 + f.stack ≤ need ∧ ∀ heap, base ≤ H.room heap → writerAssert.Cached p H heap := by
  have prices := g.price (tapJob p H flags ctx ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 1003⟩ (fun _ => ([], 0,
    0)) base need) rfl rfl (fun J heap h => h.inputs.spend.body.symm) (Nat.zero_le _) le_rfl le_rfl
  exact ⟨prices.deep, prices.cached⟩

end BtcLean.Impl.ISA.X86.WitnessTap
