import BtcLean.Impl.ISA.X86.EvalDeletionSeal

/-!
  # Publishing the shortened script from the actual temporary

  Two overlapping vector loads precede all destination writes.
  The aligned first load contains the four retained opcodes. The
  second store stops just below the four-byte direct count.

  Checked claims:
  * Both loads read the temporary and obey their alignment rules.
  * Two vector stores and the direct length store publish the result.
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

/-- The vector stores land at offsets zero and twelve. Between them
the instruction stream sets the direct length at offset 28. -/
def published (m : Memory) (sp script : Word) : Memory :=
  let a := storeLE 8 m script (readLE m (sp + 80) 8)
  let b := storeLE 8 a (script + 8) (readLE m (sp + 88) 8)
  let c := storeLE 4 b (script + 28) 4
  let d := storeLE 8 c (script + 12) (readLE m (sp + 92) 8)
  storeLE 8 d (script + 20) (readLE m (sp + 100) 8)

/-- The checked inline publication writes both halves of each vector
and sets the direct size to four. R13 keeps the deletion count. -/
theorem publish (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (len : r 5 = 4)
    (obj : readLE m (sp + 16) 8 = script) (align : (sp + 80).toNat % 16 = 0)
    (read : UserSpan p.readable sp 108) (write : UserSpan p.writable script 32) :
    CheckedArrives p ⟨base + 1025, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1095 ∧ t.fsBase = fs ∧ t.mem = published m sp script ∧
      t.regs 4 = sp ∧ t.regs 13 = r 13) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [rsp, zeroAdd, addZero, obj, align, true_and]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), rfl, rfl, ?_⟩
  simp only [put, rsp, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨Spend.xSlot read (by decide), by simpa using write.field 0 16 (by decide), ?_⟩
  have low : DisjointRead script 8 base coreAMD64FindAndDelete.size := by
    simpa using safe.storeField 0 8 (by decide)
  have a := (code.afterStore 8 (readLE m (sp + 80) 8) low).afterStore 8 (readLE m (sp + 88) 8)
      (safe.storeField 8 8 (by decide))
  rw [BitVec.add_assoc base]
  x86_block a
  simp only [len, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 4 4 (safe.storeField 28 4 (by decide))
  x86_block b
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := (b.afterStore 8 (readLE m (sp + 92) 8)
    (safe.storeField 12 8 (by decide))).afterStore 8 (readLE m (sp + 100) 8)
      (safe.storeField 20 8 (by decide))
  x86_block c
  exact ⟨(ex.2 1095 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
