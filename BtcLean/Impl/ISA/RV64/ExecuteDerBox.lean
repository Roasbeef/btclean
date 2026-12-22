import BtcLean.Impl.ISA.RV64.ExecuteDerInput
import BtcLean.Impl.ISA.Spend.DerFields
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear

/-!
  # RV64 Go conversion call for malformed DER

  All fifteen constructors use the same three slots relative to the
  conversion stack pointer. Only the error number, message header and
  return link vary across failure sites.

  Checked claims:
  * The checker reaches the linked conversion helper with the selected
    error and both required argument registers.
  * The stack writes stay inside the checker frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend Spend.DerFailure TokenizerImages
open BtcLean.Impl.Btcd.RiscV (storeLE DisjointRead)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp : Word}

/-- The conversion link returns immediately after this site's call. -/
def derLink (fault : DerFailure) : Word :=
  derOffset (some fault) + (if fault = .sequenceLength then 34 else 36)

set_option maxHeartbeats 2400000 in
-- All fifteen linked constructors are decoded and checked separately.
/-- The selected DER constructor builds the concrete Go error locally
and passes that object and the linked type descriptor to runtime.convT. -/
theorem derBox (fault : DerFailure)
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (safe : DisjointRead sp 48 btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 48 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 48) (align : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CheckSignatureEncodingBase + derOffset (some fault), r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ t.regs 1 = btcdRV64CheckSignatureEncodingBase + derLink fault ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = errorType btcdRV64ErrorITab ∧
      t.regs 11 = sp + 24 ∧ t.mem = localError m sp fault.message.1 fault) := by
  have linked := (localError_frame m sp fault.message.1 fault).mapped jumpSafe jump
  cases fault
  all_goals
    simp only [derOffset]
    rv_block mapped
    simp only [top, store64]
    apply frameStore mapped safe write align (by decide) (by decide)
    intro first
    rv_block first
    simp only [top, store64]
    apply frameStore first safe write align (by decide) (by decide)
    intro second
    rv_block second
    simp only [top, store64]
    apply frameStore second safe write align (by decide) (by decide)
    intro third
    rv_block third
    change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
    rv_block linked
    exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, by rw [top]; rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
