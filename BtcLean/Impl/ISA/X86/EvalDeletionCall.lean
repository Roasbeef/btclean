import BtcLean.Impl.ISA.X86.EvalCheckSigAppend

/-!
  # The legacy signature deletion call

  The linked signature builder returns the encoded push in RAX.
  The first argument is the existing scriptCode, on the same frame.

  Checked claims:
  * The linked call passes both addresses to FindAndDelete.
  * The pushed return link is EvalChecksig +552.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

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

/-- The actual CALL passes the locking script and the push object to
the linked FindAndDelete routine, saving the +552 return address. -/
theorem callFind
    (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (obj : r 0 = script) (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 539, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64FindAndDeleteBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalCheckSigBase + 552) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = sp + 48 ∧ t.regs 6 = script ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → t.regs i = r i) := by
  x86_block code
  simp only [rsp, obj, zeroAdd]
  refine ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Deletion
