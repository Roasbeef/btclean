import BtcLean.Impl.ISA.X86.EvalDeletionRetain
import BtcLean.Impl.ISA.MemmoveImage

/-!
  # The zero-count move before appending a retained token

  The input fragment is appended at the current end. RDX
  therefore supplies a zero count even when the fragment has
  bytes to append. The following loop writes those bytes.

  Checked claims:
  * The saved destination and ABI arguments use the current and future ends.
  * The checked call pushes the +209 link and reaches the memmove stub.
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

/-- The linked call saves the old end for the byte loop and asks
memmove to shift the empty suffix by the fragment width. -/
theorem retainMove (code : Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable coreAMD64FindAndDeleteBase coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (len : r 10 = word n) (room : h + n ≤ 25)
    (count : readLE m (sp + 8) 4 = word h) (buf : readLE m (sp + 24) 8 = atByte)
    (read : UserSpan p.readable sp 32) (store : UserSpan p.writable sp 8)
    (link : UserSpan p.writable (sp - 8) 8) :
    let dst := atByte + word h
    CheckedArrives p ⟨coreAMD64FindAndDeleteBase + 176, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (storeLE 8 m sp dst) (sp - 8) (coreAMD64FindAndDeleteBase + 209) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = dst + word n ∧ t.regs 6 = dst ∧ t.regs 2 = 0 ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → t.regs i = r i) := by
  dsimp only
  x86_block code
  simp only [rsp, zeroAdd, addZero, len, count, buf,
    (Spend.signatureWord (show h ≤ 784 by omega)).1,
    (Spend.signatureWord (show n ≤ 784 by omega)).2]
  refine ⟨read.field 8 4 (by decide), read.field 24 8 (by decide), store, ?_⟩
  have saved := code.afterStore 8 (atByte + word h) (Payload.textAway store ex)
  x86_block saved
  simp only [rsp]
  refine ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
    (BitVec.add_comm (word n) _).trans (BitVec.add_assoc _ _ _), rfl, rfl, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Deletion
