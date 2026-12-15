import BtcLean.Impl.ISA.X86.EvalDeletionTail

/-!
  # Sealing the temporary result

  At the original script end the last fragment has size zero.
  The routine rewrites the same size field, skips the byte loop
  and checks the direct count of the destination object.

  Checked claims:
  * The sealed result still records size four.
  * The original size 25 selects the inline publication.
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

/-- Adding the exhausted tail rewrites four as the temporary script
length and bypasses the trailing byte loop. -/
theorem sealCount (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (left : r 5 = 0) (endPtr : r 15 = r 3)
    (count : readLE m (sp + 108) 4 = 4)
    (read : UserSpan p.readable (sp + 108) 4)
    (store : UserSpan p.writable (sp + 108) 4) :
    CheckedArrives p ⟨base + 968, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1010 ∧ t.fsBase = fs ∧ t.mem = storeLE 4 m (sp + 108) 4 ∧
      t.regs 4 = sp ∧ t.regs 5 = 4 ∧ t.regs 13 = r 13) := by
  x86_block code
  simp only [rsp, left, zeroAdd, count]
  refine ⟨read, store, ?_⟩
  have saved := code.afterStore 4 4 (Payload.textAway store ex)
  x86_block saved
  simp only [endPtr, beq_self_eq_true, ↓reduceIte]
  exact ⟨(ex.2 1010 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, rfl, rfl⟩

/-- The original direct length selects publication without freeing
any storage associated with the input object. -/
theorem publishTest (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (obj : readLE m (sp + 16) 8 = script)
    (count : readLE m (script + 28) 4 = 25)
    (read : UserSpan p.readable (sp + 16) 8)
    (len : UserSpan p.readable (script + 28) 4) :
    CheckedArrives p ⟨base + 1010, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1025 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 13 = r 13) := by
  x86_block code
  simp only [rsp, zeroAdd, obj, count]
  exact ⟨read, len, (ex.2 1025 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
