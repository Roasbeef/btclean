import BtcLean.Impl.ISA.X86.ScanNextAccess
import BtcLean.Impl.ISA.PushOnlyImages

/-!
  # Checked x86-64 entry to IsPushOnlyScript

  The prologue saves RBP, spills the script pointer, clears the
  tokenizer with XMM15 and initializes the slice and ordinal.
  The scanner uses the same memory layout as ScriptHasOpSuccess,
  with a different entry image and return link.

  Checked claims:
  * With sufficient stack and the Go ABI zero vector the linked code
    reaches Next with the local tokenizer in RAX.
  * The stack guard, vector stores, ordinary stores and pushed link
    all have the required permissions.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (frame initMemory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags} {sp fs : Word}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (safe : DisjointRead sp 120 btcdAMD64PushOnlyBase btcdAMD64PushOnly.size)
    (frame : Framed m heap sp 120)
    (run : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly heap →
      Framed m heap sp 120 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "save " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     x86_block live 83))

local macro "clearVector " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (Framed.write (by decide) (by assumption))
     intro live written
     x86_block live 83))

/-- Every scanner call pushes the address of its Boolean test and
passes its local tokenizer to the linked Next entry. -/
theorem callNext (ex : UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size)
    (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (slot : UserSpan p.writable (sp - 8) 8) (stack : r 4 = sp) (arg : r 2 = sp + 8)
    (low : r 46 = 0) (high : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64PushOnlyBase + 83, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp - 8 ∧ t.regs 0 = sp + 8 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.mem = store64 m (sp - 8) (btcdAMD64PushOnlyBase + 91)) := by
  x86_block mapped
  rw [stack]
  refine ⟨slot, ?_, _, .refl, rfl, rfl, arg, rfl, rfl, low, high, rfl⟩
  dsimp only
  decide

/-- A successful stack check initializes the tokenizer, saves the original
caller words and reaches the scanner's first call to Next. -/
theorem start (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (ex : UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (safe : DisjointRead (frame (r 4)) 120 btcdAMD64PushOnlyBase btcdAMD64PushOnly.size)
    (write : UserSpan p.writable (frame (r 4)) 120)
    (slot : UserSpan p.writable (frame (r 4) - 8) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0) :
    let sp := frame (r 4)
    CheckedArrives p ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp - 8 ∧ t.regs 0 = sp + 8 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.mem = store64 (initMemory r m) (sp - 8) (btcdAMD64PushOnlyBase + 91)) := by
  dsimp only
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨guard, ?_⟩
  have ne : r 4 ≠ readLE m (r 14 + 16) 8 := by
    intro h
    rw [h] at room
    exact Nat.lt_irrefl _ room
  simp only [decide_eq_false (Nat.not_lt.mpr room.le), Bool.false_or, beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  have bp : frame (r 4) + 96 = r 4 - 8 := by rw [frame, BitVec.sub_add_cancel]
  have canWrite : UserSpan p.writable (r 4 - 8) 8 := by
    rw [← bp]
    exact write.field 96 8 (by decide)
  refine ⟨canWrite, ?_⟩
  have first : Framed m (storeLE 8 m (r 4 - 8) (r 5)) (frame (r 4)) 120 := by
    rw [← bp]
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have pushed := first.mapped safe mapped
  x86_block pushed
  simp only [zeroAdd]
  rw [← frame]
  save mapped safe write
  iterate 6
    simp only [zeroAdd, low, high, BitVec.reduceAdd]
    clearVector mapped safe write
  iterate 4
    simp only [zeroAdd]
    save mapped safe write
  rename_i current stable
  apply callNext ex current slot
  · rfl
  · rfl
  · exact low
  · exact high

end BtcLean.Impl.ISA.X86.PushOnly
