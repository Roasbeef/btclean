import BtcLean.Impl.ISA.RV64.ExecuteCompactHugeTest
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputBytes

/-!
  # The two calls of the RV64 nine-byte CompactSize form

  Checked claims:
  * The first call passes the marker as a slice of one byte.
  * After a nil error the second call passes the eight bytes of the count.
  * The return forwards both error words through the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp b table digest v : Word}

/-- The marker goes to the buffer, and the live method gets it with length
one. -/
theorem compactHugeTag {entry : Word}
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead (r 14) 8 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable (r 14) 8) (aligned : (r 14).toNat % 8 = 0)
    (read : DataAccess p.readable (r 10 + 24) 8)
    (method : readLE (storeLE 1 m (r 14) (-1)) (r 10 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 278, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteVarIntBufBase + 300 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧ t.regs 11 = r 14 ∧
      t.regs 12 = 1 ∧ t.regs 13 = r 16 ∧ t.mem = storeLE 1 m (r 14) (-1)) := by
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have first := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at first
  rv_block mapped
  refine ⟨access, ?_⟩
  have tag := mapped.afterStore 1 (-1) first
  rv_block tag
  simp only [method, BitVec.reduceAdd, site]
  exact ⟨read, _, .refl, by repeat' constructor⟩

/-- After a nil error the eight bytes of the count go to the buffer. -/
theorem compactHugeFill
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (load : Span p.readable sp 104) (even : sp.toNat % 8 = 0) (top : r 2 = sp) (ok : r 11 = 0)
    (safe : DisjointRead b 8 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable b 8) (aligned : b.toNat % 8 = 0)
    (value : readLE m (sp + 72) 8 = v) (len : readLE m (sp + 88) 8 = 8)
    (buffer : readLE m (sp + 80) 8 = b) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 300, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + 378 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 6 = 8 ∧ t.regs 11 = b ∧ t.mem = amountBytes m b v) := by
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have first := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at first
  rv_block mapped
  rw [ite_eq_right (by rw [ok]; decide)]
  rv_block mapped
  simp only [top, len, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot load even (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, value, buffer, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot load even (by decide) (by decide) (by decide),
    Spend.rvSlot load even (by decide) (by decide) (by decide), access, ?_⟩
  have saved := mapped.afterStore 1 v first
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 8) (safe.storeField 1 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 16) (safe.storeField 2 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 24) (safe.storeField 3 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 32) (safe.storeField 4 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 40) (safe.storeField 5 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 1 (v >>> 48) (safe.storeField 6 1 (by decide))
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, by repeat' constructor⟩

/-- The live method gets the eight bytes of the count. -/
theorem compactHugeCall {entry : Word}
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (load : Span p.readable sp 104) (even : sp.toNat % 8 = 0) (top : r 2 = sp)
    (tab : readLE m (sp + 48) 8 = table) (dst : readLE m (sp + 56) 8 = digest)
    (read : DataAccess p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 378, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteVarIntBufBase + 394 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = digest ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 6 ∧ t.regs 13 = readLE m (sp + 96) 8 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, tab, dst, method, BitVec.reduceAdd, site]
  exact ⟨Spend.rvSlot load even (by decide) (by decide) (by decide), read,
    Spend.rvSlot load even (by decide) (by decide) (by decide),
    Spend.rvSlot load even (by decide) (by decide) (by decide), _, .refl, rfl, rfl, top, by
      repeat' constructor⟩

/-- The return reloads the caller's link and moves both error words. -/
theorem compactHugeReturn (link : Word)
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 394, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 40 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
