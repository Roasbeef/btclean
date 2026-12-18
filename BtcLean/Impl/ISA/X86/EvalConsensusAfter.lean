import BtcLean.Impl.ISA.X86.EvalConsensusGate
import BtcLean.Impl.ISA.X86.EvalEncodingReturn

/-!
  # The strict DER predicate returns to the policy tests

  Only the signature-encoding error uses the status pointer on this
  path. A valid result rejoins the common success block.

  Checked claims:
  * A true return bypasses both low-S and strict hash-type checks.
  * A false return writes error 23 and reaches the guarded epilogue.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus


open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}
  {flags : Script.Flags}

/-- A true DER result reaches success with both additional policy masks clear. -/
theorem strictPass (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (mask : r 5 = argument flags) (ok : r 0 = 1) :
    CheckedArrives p ⟨base + 163, r, f, m, fs⟩ (fun t =>
      t.pc = base + 106 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp + 96) := by
  x86_block code
  rw [ok, ite_eq_right (by decide)]
  x86_block code
  rw [mask, (masks flags).2.2.2.2.1, ite_eq_left (by decide)]
  x86_block code
  rw [mask, hashType, ite_eq_left (by decide)]
  exact ⟨(ex.2 106 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top⟩

/-- A false DER result under a live status address writes the exact error
and enters the common guard test with zero in EAX. -/
theorem strictFail (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (status : r 12 = data) (failed : r 0 = 0)
    (nz : data ≠ 0) (write : UserSpan p.writable data 4) :
    CheckedArrives p ⟨base + 163, r, f, m, fs⟩ (fun t =>
      t.pc = base + 111 ∧ t.fsBase = fs ∧ t.mem = storeLE 4 m data 23 ∧
      t.regs 4 = sp + 96 ∧ t.regs 0 = 0) := by
  x86_block code
  rw [failed, ite_eq_left (by decide)]
  x86_block code
  rw [status, ite_eq_right (by simpa only [beq_iff_eq] using nz)]
  x86_block code
  simp only [status, addZero, zeroAdd]
  refine ⟨write, ?_⟩
  have changed := code.afterStore 4 23 (Payload.textAway write ex)
  x86_block changed
  exact ⟨(ex.2 111 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Consensus
