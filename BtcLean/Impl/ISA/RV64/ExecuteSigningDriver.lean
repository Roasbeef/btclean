import BtcLean.Impl.ISA.RV64.ExecuteSigningClosure

/-!
  # The RV64 signing call to DoubleHashRaw

  Checked claims:
  * The caller loads and writes the four-byte method and sets link +502.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The final capture writes only the low four bytes of the method. -/
def signingTag (m : Memory) (sp : Word) : Memory :=
  storeLE 4 m (sp + 224) (readLE m (sp + 272) 4)

/-- The checked direct call passes the closure address to the linked driver. -/
theorem signingDriver
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 490, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase ∧ t.regs 1 = btcdRV64CalcSignatureHashBase + 502 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 208 ∧ t.mem = signingTag m sp) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have code := mapped.afterStore 4 (readLE m (sp + 272) 4)
    (safe.storeField 224 4 (by decide))
  rv_block code
  simp only [top]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
