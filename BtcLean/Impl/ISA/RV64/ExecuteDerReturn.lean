import BtcLean.Impl.ISA.RV64.ExecuteDerBody

/-!
  # RV64 nil return after successful DERSIG checks

  Checked claims:
  * With the LOW_S bit clear, the measured final conditional
    reaches the second nil return and restores the caller's frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sig : List UInt8}

/-- The post-DERSIG nil epilogue returns through the link saved
by this invocation of the signature checker. -/
theorem derReturn {sp ra : Word}
    (code : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (off : (r 5 &&& 128 == 0) = true) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckSignatureEncodingBase + 374, r, m⟩
      (PolicyBack m sp ra (r 27)) := by
  unfold PolicyBack
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckSignatureEncodingBase
        btcdRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  rv_block code
  rw [ite_eq_left off]
  rv_block code
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
