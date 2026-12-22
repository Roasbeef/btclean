import BtcLean.Impl.ISA.X86.ExecuteDerInput
import BtcLean.Impl.ISA.Spend.DerFields
import BtcLean.Impl.ISA.X86.ExecuteReadAccess

/-!
  # x86-64 Go conversion call for malformed DER

  All fifteen constructors use the same three slots relative to the
  conversion stack pointer. Only the error number, message header and
  return link vary across failure sites.

  Checked claims:
  * The checker reaches the linked conversion helper with the selected
    error and both required argument registers.
  * The stack writes stay inside the checker frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open Spend Spend.DerFailure TokenizerImages
open BtcLean.Impl.Btcd.RiscV (storeLE DisjointRead)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sp : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The conversion link returns immediately after this site's call. -/
def derLink (fault : DerFailure) : Word :=
  derOffset (some fault) + 47

set_option maxHeartbeats 2400000 in
-- All fifteen linked constructors are decoded and checked separately.
/-- The selected DER constructor builds the concrete Go error locally
and passes that object and the linked type descriptor to runtime.convT. -/
theorem derBox (fault : DerFailure)
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (write : UserSpan p.writable sp 48) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CheckSignatureEncodingBase + derOffset (some fault), r, f, m, fs⟩
      (fun t =>
        t.pc = btcdAMD64ConvTBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.regs 0 = errorType btcdAMD64ErrorITab ∧ t.regs 3 = sp + 24 ∧
        t.mem = storeLE 8 (localError m sp fault.message.2.1 fault) sp
          (btcdAMD64CheckSignatureEncodingBase + derLink fault)) := by
  have safe := missesText write ex
  have first := mapped.afterStore 8 (word fault.code) (safe.storeField 24 8 (by decide))
  have second := first.afterStore 8 fault.message.2.1 (safe.storeField 32 8 (by decide))
  have third := second.afterStore 8 fault.message.2.2 (safe.storeField 40 8 (by decide))
  cases fault
  all_goals
    simp only [derOffset]
    x86_block mapped
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_block first
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_block second
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_block third
    simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd, BitVec.add_zero]
    refine ⟨?_, ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simpa using write.field 0 8 (by decide)
    dsimp only
    decide

end BtcLean.Impl.ISA.X86.Execute
