import BtcLean.Impl.ISA.X86.EvalCheckerReturn
import BtcLean.Impl.ISA.X86.EvalEncodingBranch

/-!
  # A successful checker result in the x86-64 CHECKSIG helper

  The linked helper writes the Boolean to the caller's output slot
  and then continues at the script storage test.

  Checked claims:
  * A one-byte success reaches the ordinary helper status check.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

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

/-- A true checker result writes one to the caller's Boolean slot. -/
theorem positive (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (passed : r 0 = 1)
    (dst : r 15 = data) (write : UserSpan p.writable data 1) :
    CheckedArrives p ⟨base + 716, r, f, m, fs⟩ (fun t =>
      t.pc = base + 594 ∧ t.mem = storeLE 1 m data 1 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 0 = 1) := by
  x86_block code
  simp only [zeroAdd, addZero, passed, dst]
  refine ⟨write, ?_⟩
  have mapped := code.afterStore 1 1 (Payload.textAway write ex)
  x86_block mapped
  simp only [passed]
  rw [ite_eq_left (by decide)]
  exact ⟨(ex.2 594 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, passed⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
