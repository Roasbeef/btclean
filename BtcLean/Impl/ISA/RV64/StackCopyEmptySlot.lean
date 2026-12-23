import BtcLean.Impl.ISA.RV64.StackCopyGrowth

/-!
  # Copying an empty vector into an enlarged RV64 stack

  After allocating the new array the constructor reads the source
  cursors. Matching cursors skip the payload allocation even when
  the original buffer has a nonzero capacity.

  Checked claims:
  * The linked helper zeros all three words in the appended slot.
  * The next instruction starts moving the preceding headers.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard beginPtr endPtr capacity dest slot offset : Word}

private theorem writeNullField {a v pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64StackCopy.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (run : Text.Mapped base coreRV64StackCopy (store64 m a v) →
      CheckedArrives p ⟨pc, regs, store64 m a v⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, regs, store64 m a v⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m v).trans (mapped i hi)

private theorem firstNullField {a : Word} {allow : Word → Prop}
    (h : Span allow a 24) (aligned : a.toNat % 8 = 0) :
    DataAccess allow a 8 := by
  exact ⟨aligned, by simpa using h.field 0 8 (by decide)⟩

local macro "nullFieldWrite " ex:ident access:ident aligned:ident : tactic =>
  `(tactic|
    (apply writeNullField $ex
     · first
       | exact Spend.rvSlot $access $aligned (by decide) (by decide) (by decide)
       | exact firstNullField $access $aligned
     · assumption
     intro now
     rv_block now))

private def nullSlot (m : Memory) (addr : Word) : Memory :=
  let head := clearHeader m addr
  store64 (store64 (store64 head (addr + 0) 0) (addr + 16) 0) (addr + 8) 0

private theorem nullSlot_frame (m : Memory) (addr : Word) :
    Scan.Framed m (nullSlot m addr) addr 24 := by
  unfold nullSlot
  iterate 3 apply Scan.Framed.write (by decide)
  exact clearHeader_frame m addr

private theorem nullSlot_header (m : Memory) (addr : Word) :
    Output.Header (nullSlot m addr) addr 0 0 0 := by
  unfold nullSlot Output.Header
  conv => lhs; arg 1; arg 2; rw [← show addr + 0 = addr from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

set_option maxHeartbeats 2200000 in
-- The constructor checks both cursor loads and all six fetched stores.
/-- With equal source cursors the linked constructor installs the null
header at the insertion point and starts moving the old headers. -/
theorem beginNullMove (mapped : Text.Mapped base coreRV64StackCopy m)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable slot 24) (fa : slot.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (different : beginPtr ≠ endPtr)
    (held : AcrossAt sp guard beginPtr endPtr capacity offset r regs)
    (ptr : regs 10 = dest) (atSlot : offset + dest = slot)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 446, regs, m⟩ (fun t =>
      t.pc = base + 210 ∧ Moving sp guard beginPtr endPtr capacity dest beginPtr dest r t.regs ∧
      Scan.Framed m t.mem slot 24 ∧ Output.Header t.mem slot 0 0 0) := by
  obtain ⟨keep, last, cap, old, dst, point, delta, src⟩ := held
  rv_block mapped
  rv_block mapped
  rw [src, delta, ptr, atSlot]
  refine ⟨Spend.rvSlot source va (by decide) (by decide) (by decide),
    firstNullField source va, ?_⟩
  rw [input]
  iterate 3 nullFieldWrite ex space fa
  rw [ite_eq_left (by simp)]
  rename_i cleared
  rv_block cleared
  iterate 2 nullFieldWrite ex space fa
  rename_i empty
  rv_block empty
  nullFieldWrite ex space fa
  rw [old, point, ite_eq_right (by simp [different])]
  rename_i ready
  rv_block ready 210
  refine ⟨_, .refl, rfl, ⟨keep, last, cap, old, dst, rfl, point, old, rfl⟩, ?_⟩
  simpa only [nullSlot, clearHeader, show slot + 0 = slot from BitVec.add_zero _] using
    And.intro (nullSlot_frame m slot) (nullSlot_header m slot)

end BtcLean.Impl.ISA.RV64.StackCopy
