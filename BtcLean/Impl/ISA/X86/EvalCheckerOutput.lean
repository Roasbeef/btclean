import BtcLean.Impl.ISA.X86.EvalCheckerReturn
import BtcLean.Impl.ISA.X86.EvalEncodingBranch

/-!
  # Consume a negative transaction checker reply

  The method's false Boolean is not EvalChecksig's return value.
  With NULLFAIL disabled the caller reloads the earlier encoding
  success byte and takes the ordinary cleanup branch.

  Checked claims:
  * The zero byte is written through the original output pointer.
  * RAX holds one at +594 and the prior frame remains intact.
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

/-- A false checker return stores zero in the output slot. The clear
flags skip NULLFAIL, and the encoding byte supplies one in EAX. -/
theorem negative (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (failed : r 0 = 0) (clear : r 13 = 0)
    (dst : r 15 = data) (write : UserSpan p.writable data 1)
    (read : UserSpan p.readable (sp + 8) 1)
    (away : DisjointRead data 1 (sp + 8) 1) (one : readLE m (sp + 8) 1 = 1) :
    CheckedArrives p ⟨base + 716, r, f, m, fs⟩ (fun t =>
      t.pc = base + 594 ∧ t.mem = storeLE 1 m data 0 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 0 = 1) := by
  x86_block code
  simp only [zeroAdd, addZero, failed, dst]
  refine ⟨write, ?_⟩
  have mapped := code.afterStore 1 0 (Payload.textAway write ex)
  x86_block mapped
  rw [failed, ite_eq_right (by decide)]
  x86_block mapped
  simp only [clear, top, zeroAdd, away.read_store, one]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨(ex.2 594 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
