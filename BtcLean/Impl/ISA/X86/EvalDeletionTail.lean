import BtcLean.Impl.ISA.X86.EvalDeletionReturn

/-!
  # An empty trailing fragment after a match

  At script exhaustion both remaining counts are zero. The linked
  routine still prepares one memmove at the end of its four-byte
  result before publishing it to the caller.

  Checked claims:
  * The checked call passes two copies of the actual one-past pointer.
  * The requested move has count zero and a +968 return address.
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

/-- On the matching branch the remaining fragment is empty and
the four-byte result is still inline at the final memmove call. -/
theorem finalMove (code : Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable coreAMD64FindAndDeleteBase coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (left : r 5 = 0) (signed : r 12 = 0)
    (count : readLE m (sp + 8) 4 = 4)
    (read : UserSpan p.readable (sp + 8) 4) (store : UserSpan p.writable sp 8)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64FindAndDeleteBase + 904, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (storeLE 8 m sp (sp + 84)) (sp - 8)
        (coreAMD64FindAndDeleteBase + 968) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = sp + 84 ∧ t.regs 6 = sp + 84 ∧ t.regs 2 = 0 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = 0 ∧ t.regs 13 = r 13 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [rsp, zeroAdd, count]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [left]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [rsp, zeroAdd, addZero, count, signed]
  refine ⟨read, read, store, ?_⟩
  have saved := code.afterStore 8 (sp + 84) (Payload.textAway store ex)
  x86_block saved
  simp only [rsp]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, left, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
