import BtcLean.Impl.ISA.RV64.ExecutePolicyStart

/-!
  # The RV64 signature and public-key encoding masks

  Checked claims:
  * Both distinct mask sequences lead to their respective nil returns
    when the flag word is zero.
  * Each epilogue restores the saved link and original stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The return site receives a nil error, the caller's original stack
pointer and thread, and exactly the memory left by the prologue. -/
def PolicyBack (m : Memory) (sp ra g : Word) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = g ∧ t.mem = m ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0

/-- A zero flag word skips the three signature encoding checks
and returns through the actual link saved on the stack. -/
theorem signatureMasks
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding.size)
    (flags : r 5 = 0) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckSignatureEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) := by
  unfold PolicyBack
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckSignatureEncodingBase
        btcdRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  rv_block mapped
  rw [flags, ite_eq_right (by decide)]
  rv_block mapped
  rw [flags, ite_eq_right (by decide)]
  rv_block mapped
  rw [flags, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The witness-key and strict-encoding flag tests both skip their
checks and return nil through the saved link when flags are zero. -/
theorem keyMasks
    (mapped : Mapped btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding m)
    (ex : TextAccess p btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding.size)
    (flags : r 5 = 0) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckPubKeyEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) := by
  unfold PolicyBack
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckPubKeyEncodingBase
        btcdRV64CheckPubKeyEncoding.size) := Need.some.mpr ex
  rv_block mapped
  rw [flags, ite_eq_left (by decide)]
  rv_block mapped
  rw [flags, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
