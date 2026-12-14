import BtcLean.Impl.ISA.RV64.ExecuteDupRead

/-!
  # The RV64 DupN append and return

  The old and new headers refer to the same payload. The barrier
  comparison guards the final pointer store.

  Checked claims:
  * The linked append performs the four stores in StackPush.write.
  * The repeat counter reaches zero and DupN returns nil on its saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

/-- The linked push writes the new depth followed by the incoming
slice length, capacity and pointer, with no write barrier call. -/
theorem dupStore (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (safe : DisjointRead vm 440 btcdRV64DupNBase btcdRV64DupN.size)
    (slot : DisjointRead (StackPush.slot main d) 24 btcdRV64DupNBase
      btcdRV64DupN.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 10 = vm + 288) (array : r 16 = main) (len : r 15 = word (d + 1))
    (stride : r 8 = 24) :
    CheckedArrives p ⟨btcdRV64DupNBase + 348, r, m⟩ (fun t =>
      t.pc = btcdRV64DupNBase + 114 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 11 = r 11 ∧ t.mem = StackPush.write m vm main d (r 7) (r 9) (r 6)) := by
  rv_block mapped
  simp only [ptr, len, store64, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [stride, len, array, BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, store64]
  rw [slotAddress main d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 (r 9) (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 (r 6) (slot.storeField 16 8 (by decide))
  rv_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block last
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa using Spend.rvSlot items aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  simp [StackPush.write, store64]

/-- The final iteration decrements the counter to zero. DupN restores
the caller's stack pointer and returns nil through the saved link. -/
theorem leaveDup (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (one : r 11 = 1) (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DupNBase + 114, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DupNBase btcdRV64DupN.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [one, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
