import BtcLean.Impl.ISA.X86.EvalEncodingCall
import BtcLean.Impl.ISA.X86.CallTable

/-!
  # Call the first virtual signature checker method

  A successful encoding check supplies the saved AL and the branch
  condition. Three separate word reads supply the receiver, the
  table pointer and the destination of the checked indirect call.

  Checked claims:
  * The nonzero AL path writes one byte and reaches +693.
  * The call pushes +716 and passes the two argument vectors, the
    active script, zero version and the observed receiver.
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

/-- The encoding success byte goes to the local spill and the
caller falls through to the virtual dispatch with all registers intact. -/
theorem success (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (ok : r 0 = 1) (top : r 4 = sp) (w : UserSpan p.writable (sp + 8) 1) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 685, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalCheckSigBase + 693 ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (sp + 8) 1 ∧ t.regs = r) := by
  x86_block code
  simp only [top, ok, zeroAdd]
  refine ⟨w, ?_⟩
  have safe := code.afterStore 1 1 (Payload.textAway w ex)
  x86_block safe
  rw [ok, ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The three observed words determine the destination and receiver.
The CALL pushes the next instruction and retains the callee-save set. -/
theorem invoke {obj slot : Word}
    (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (version : r 3 = 0)
    (receiver : readLE m sp 8 = obj) (table : readLE m obj 8 = slot)
    (method : readLE m slot 8 = coreAMD64CheckECDSASignatureBase)
    (r1 : UserSpan p.readable sp 8) (r2 : UserSpan p.readable obj 8)
    (r3 : UserSpan p.readable slot 8) (write : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 693, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64CheckECDSASignatureBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalCheckSigBase + 716) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = obj ∧ t.regs 6 = r 5 ∧ t.regs 2 = r 12 ∧
      t.regs 1 = sp + 48 ∧ t.regs 8 = 0 ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  simp only [top, version, zeroAdd, addZero, receiver, table, method]
  refine ⟨r1, r2, ⟨r3, write⟩, ?_⟩
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Checker
