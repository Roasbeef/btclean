import BtcLean.Impl.ISA.X86.EvalSignatureRequest

/-!
  # Publishing the external prevector

  After the old bytes have been copied the object itself changes
  representation. Its first word now points at the allocation. The
  capacity is an ordinary 32-bit count, and the size is biased by 29.

  Checked claims:
  * The pointer, capacity and biased count are stored at offsets
    zero, eight and twenty-eight before the epilogue.
  * The three writes stay inside the original 32-byte object.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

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

/-- The original object records the new buffer, its requested capacity
and the previous header width with the external-storage bias. -/
def published (m : Memory) (script data : Word) (h n : Nat) : Memory :=
  storeLE 4 (storeLE 4 (storeLE 8 m script data) (script + 8) (word n))
    (script + 28) (word (h + 29))

/-- Publication only changes the 32-byte prevector object. -/
theorem published_frame (m : Memory) (script data : Word) (h n : Nat) :
    Scan.Framed m (published m script data h n) script 32 := by
  unfold published
  iterate 2 apply Scan.Framed.write (by decide)
  intro a k gap
  exact (show DisjointRead script 8 a k from fun i hi =>
    le_trans (by decide) (gap i hi)).read_store _ _

/-- The checked stores publish the actual pointer, capacity and biased
old length, retaining the caller's stack and high saved registers. -/
theorem resizePublish
    (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (dst : r 0 = data) (obj : r 3 = script) (old : r 12 = word h) (cap : r 5 = word n)
    (small : h ≤ 3) (write : UserSpan p.writable script 32) :
    CheckedArrives p ⟨base + 173, r, f, m, fs⟩ (fun t =>
      t.pc = base + 50 ∧ t.fsBase = fs ∧ t.mem = published m script data h n ∧
      t.regs 4 = r 4 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  have slot : DisjointRead script 8 base coreAMD64PrevectorChange.size :=
    fun i hi => le_trans (by decide) (safe i hi)
  have bias := Spend.signatureBiased (by omega : h ≤ 523)
  x86_block code
  simp only [dst, obj, zeroAdd, addZero, old, bias.1, bias.2.1]
  refine ⟨?_, ?_⟩
  · simpa using write.field 0 8 (by decide)
  have addr := code.afterStore 8 data slot
  x86_block addr
  simp only [obj, cap, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have room := addr.afterStore 4 (word n) (safe.storeField 8 4 (by decide))
  x86_block room
  simp only [obj, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have count := room.afterStore 4 (word (h + 29)) (safe.storeField 28 4 (by decide))
  x86_block count
  exact ⟨(ex.2 50 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
