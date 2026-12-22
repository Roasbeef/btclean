import BtcLean.Impl.ISA.Spend.ConstructorFlags
import BtcLean.Impl.ISA.RV64.ExecutePolicyMasks
import BtcLean.Impl.ISA.X86.ExecuteEncodingFlags

/-!
  # Consensus flags at the two btcd encoding checks

  The first signature test is DERSIG. The remaining signature bits
  and both key policy bits are absent from every consensus word.

  Checked claims:
  * Both instruction sequences select strict encoding precisely under DERSIG.
  * When DERSIG is off all remaining signature masks are clear.
  * Both key encoding masks are always clear.
-/

namespace BtcLean.Impl.ISA.Spend

open SpendImages

/-- Both linked signature checks branch on exactly the consensus DERSIG bit. -/
theorem btcdFlagArgument_der (f : Script.Flags) :
    let w := btcdFlagArgument f
    (w &&& 64 != 0) = f.derSig ∧ w.getLsbD 6 = f.derSig := by
  cases f
  decide +revert +kernel

/-- With DERSIG disabled, every test on the signature check's
nil-return path skips its corresponding constraint. -/
theorem btcdFlagArgument_skipSignature (f : Script.Flags) (off : f.derSig = false) :
    let w := btcdFlagArgument f
    RV64.Execute.PolicySkip btcdRV64CheckSignatureEncodingBase w ∧
      X86.Execute.EncodingSkip 1313 w := by
  unfold RV64.Execute.PolicySkip X86.Execute.EncodingSkip
  cases f
  decide +revert +kernel

/-- The selected consensus word always skips the two public-key
encoding constraints, independently of DERSIG. -/
theorem btcdFlagArgument_skipKey (f : Script.Flags) :
    let w := btcdFlagArgument f
    RV64.Execute.PolicySkip btcdRV64CheckPubKeyEncodingBase w ∧
      X86.Execute.EncodingSkip 252 w := by
  unfold RV64.Execute.PolicySkip X86.Execute.EncodingSkip
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
