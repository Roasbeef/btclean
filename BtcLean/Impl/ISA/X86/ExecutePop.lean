import BtcLean.Impl.ISA.X86.ExecuteNip

/-!
  # The x86-64 truth value of an empty stack item

  On return from nipN, the method checks the error and compares
  the slice length to the starting index. At length zero the loop
  exits before any element load.

  Checked claims:
  * The caller's frame and return addresses survive the checked pop.
  * PopBool returns false and nil for an empty item.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs bp ra : Word}

/-- PopBool returns false on the nil slice to the
supplied caller link with the original frame pointer. -/
theorem leavePopEmptyAt {caller ret : Word}
    (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 296)
    (saved : readLE m (sp + 312) 8 = caller)
    (link : readLE m (sp + 320) 8 = ret)
    (user : ret.toNat < 2 ^ 47)
    (nil : r 7 = 0) (empty : r 3 = 0) :
    RunToRet (some p) ⟨btcdAMD64PopBoolBase + 22, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = caller ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  rw [empty, ite_eq_left (by decide)]
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 320) 8).toNat < 2 ^ 47 := by rw [link]; exact user
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- With a nil error and a zero-length slice the loop reads no
payload bytes and returns false to the final condition check. -/
theorem leavePopEmpty (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 296)
    (saved : readLE m (sp + 312) 8 = sp + 368)
    (link : readLE m (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 314)
    (nil : r 7 = 0) (empty : r 3 = 0) :
    RunToRet (some p) ⟨btcdAMD64PopBoolBase + 22, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 314 ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = sp + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) :=
  leavePopEmptyAt mapped ex read top saved link (by decide) nil empty

/-- The condition check saves the loop's base pointer and then
pushes the address that follows the PopBool call. -/
def conditionStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 368) (sp + 400)) (sp + 320)
    (btcdAMD64CheckErrorConditionBase + 314)

/-- The four writes before nipN stay in the execution frame. -/
theorem toNip_framed (m : Memory) (sp : Word) :
    Framed m (popStores (conditionStores m sp) sp) sp 440 := by
  unfold popStores conditionStores
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The final pop writes the saved caller words and depth d. -/
def poppedAt (m : Memory) (sp vm : Word) (d : Nat) : Memory :=
  nippedAt (popStores (conditionStores m sp) sp) sp vm d

/-- From the final condition entry the four stack writes precede
the nipN frame and main depth update. -/
def popped (m : Memory) (sp vm : Word) : Memory :=
  nipped (popStores (conditionStores m sp) sp) sp vm

/-- Writing the remaining stack depth d preserves the saved
frame pointer and caller links. -/
theorem poppedAt_links (d : Nat) (apart : DisjointRead sp 440 vm 440) (outer : Outer m sp bp ra) :
    let out := poppedAt m sp vm d
    readLE out (sp + 312) 8 = sp + 368 ∧
    readLE out (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 314 ∧
    readLE out (sp + 368) 8 = sp + 400 ∧ Outer out sp bp ra := by
  have depth := apart.flip.storeField 296 8 (by decide)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440) :
      readLE (poppedAt m sp vm d) (sp + off) 8 =
        readLE (storeLE 8 (popStores (conditionStores m sp) sp)
          (sp + 280) (sp + 312)) (sp + off) 8 :=
    DisjointRead.read_store (by simpa using depth.field off.toNat 8 fits) _ _
  simp (disch := decide) only [Outer, keep, popStores, conditionStores,
    DisjointRead.read_field, Scan.read_eight]
  exact ⟨trivial, trivial, trivial, outer⟩

/-- PopBool's saved frame pointer, link and callers' slots survive
the write to the separate main stack header. -/
theorem popped_links (apart : DisjointRead sp 440 vm 440) (outer : Outer m sp bp ra) :
    let out := popped m sp vm
    readLE out (sp + 312) 8 = sp + 368 ∧
    readLE out (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 314 ∧
    readLE out (sp + 368) 8 = sp + 400 ∧ Outer out sp bp ra := by
  exact poppedAt_links 0 apart outer

/-- Writing depth d and the stack words preserves all protected
reads outside the frame. -/
theorem poppedAt_kept (d : Nat)
    {live : Word → Prop} {old : Word} (free : StackClear live old)
    (engine : Allocated p live old vm 440) (kept : Preserved live old 296 m heap) :
    Preserved live old 296 m (poppedAt heap (child old) vm d) := by
  intro a n alive outside
  have safe := separate (free a n alive outside)
  have slot := safe.storeField 280 8 (by decide)
  have depth := (engine.apart alive).storeField 296 8 (by decide)
  exact (depth.read_store _ _).trans ((slot.read_store _ _).trans
    ((toNip_framed _ _ a n safe).trans (kept a n alive outside)))

/-- All caller-protected reads survive the frame writes and the
engine's depth decrement. -/
theorem popped_kept {live : Word → Prop} {old : Word} (free : StackClear live old)
    (engine : Allocated p live old vm 440) (kept : Preserved live old 296 m heap) :
    Preserved live old 296 m (popped heap (child old) vm) := by
  exact poppedAt_kept 0 free engine kept

end BtcLean.Impl.ISA.X86.Execute
