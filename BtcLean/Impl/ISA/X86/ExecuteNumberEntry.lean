import BtcLean.Impl.ISA.X86.ExecutePositiveEntry

/-!
  # The checked x86-64 PushInt allocation request

  The positive constant call uses a 192-byte region below the
  first tokenizer frame. The low word is the pushed makeslice
  link. The receiver and value spills are in dispatcher space.

  Checked claims:
  * PushInt saves the dispatcher base pointer, receiver and value.
  * For any nonzero integer the linked code requests a byte slice
    with length zero and capacity nine.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs bp ptr val : Word} {f : Flags}

/-- The dispatcher link is followed in execution order by the
saved BP, receiver, integer and the return link for makeslice. -/
def numberFrame (m : Memory) (sp bp ptr val : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 120)
    (btcdAMD64DispatchOpcodeBase + 485)) (sp + 112) bp) (sp + 128) ptr) (sp + 136) val)
    (sp + 0) (btcdAMD64PushIntBase + 55)

/-- All five stores fit in the 192-byte region below the tokenizer. -/
theorem numberFrame_framed (m : Memory) (sp bp ptr val : Word) :
    Framed m (numberFrame m sp bp ptr val) sp 192 := by
  unfold numberFrame
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Both links and all three spills are present on entry to makeslice. -/
theorem numberFrame_saved (m : Memory) (sp bp ptr val : Word) :
    let out := numberFrame m sp bp ptr val
    readLE out (sp + 0) 8 = btcdAMD64PushIntBase + 55 ∧ readLE out (sp + 112) 8 = bp ∧
    readLE out (sp + 120) 8 = btcdAMD64DispatchOpcodeBase + 485 ∧
    readLE out (sp + 128) 8 = ptr ∧ readLE out (sp + 136) 8 = val := by
  simp (disch := decide) only [numberFrame, DisjointRead.read_field, Scan.read_eight]
  trivial

private theorem addZeroLeft (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The linked method passes the byte type, zero length and
capacity nine to makeslice after saving the receiver and integer. -/
theorem requestNumber (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (safe : DisjointRead sp 192 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (write : UserSpan p.writable sp 192)
    (top : r 4 = sp + 120) (base : r 5 = bp) (receiver : r 0 = ptr)
    (value : r 3 = val) (nonzero : val ≠ 0)
    (away : DisjointRead sp 192 (r 14 + 16) 8)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 120).toNat) :
    CheckedArrives p ⟨btcdAMD64PushIntBase, r, f,
      storeLE 8 m (sp + 120) (btcdAMD64DispatchOpcodeBase + 485), fs⟩ (fun t =>
        t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp + 0 ∧ t.regs 5 = sp + 112 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.regs 0 = btcdAMD64ByteTypeBase ∧ t.regs 3 = 0 ∧ t.regs 1 = 9 ∧
        t.mem = numberFrame m sp bp ptr val) := by
  have entry := mapped.afterStore 8 (btcdAMD64DispatchOpcodeBase + 485)
    (safe.storeField 120 8 (by decide))
  x86_block entry
  simp only [addZeroLeft, top]
  refine ⟨guard, ?_⟩
  erw [(away.storeField 120 8 (by decide)).read_store _ _, ite_eq_right (above room)]
  x86_block entry
  simp only [top, base, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have first := entry.afterStore 8 bp (safe.storeField 112 8 (by decide))
  x86_block first
  simp only [addZeroLeft, receiver, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have second := first.afterStore 8 ptr (safe.storeField 128 8 (by decide))
  x86_block second
  rw [value, ite_eq_right (by simpa using nonzero)]
  x86_block second
  simp only [addZeroLeft, value, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have third := second.afterStore 8 val (safe.storeField 136 8 (by decide))
  x86_block third
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
