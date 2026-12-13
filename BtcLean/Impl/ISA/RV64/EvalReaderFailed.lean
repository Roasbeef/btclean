import BtcLean.Impl.ISA.Core.EmptyVector
import BtcLean.Impl.ISA.RV64.EvalReaderVector

/-!
  # A failed push read in the RV64 interpreter

  A truncated length or payload cannot require more output space.
  The initially unallocated vector is still empty after the call.

  Checked claims:
  * The linked reader returns false at the interpreter's result test.
  * The cursor advances by the failed read length and the opcode is invalid.
  * The saved registers and all reads outside the two references and
    reader frame retain their original values.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base data guard : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {op : UInt8} {tail : List UInt8}

/-- A failed read preserves the caller and reports the invalid marker
and exact cursor with a zero success word. -/
def ReadFailed (base data : Word) (bytes : List UInt8) (r : Nat → Word) (m : Memory)
    (t : State) : Prop :=
  t.pc = base + 400 ∧ GetOp.Restored (put r 1 (base + 400)) t.regs ∧
    (slots (r 2)).Preserved 112 m t.mem ∧ t.regs 10 = 0 ∧
    readLE t.mem (r 2 + 204) 4 = 0xff ∧
    readLE t.mem (r 2 + 208) 8 = data + word (failedAdvance bytes)

/-- At a malformed push the linked call returns false without allocating
or releasing memory. Its output fields agree with the failed token read. -/
theorem readFailed (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (refs : References m (r 2)) (endAt : EndAt m (r 18) (r 27))
    (size : DataAccess p.readable (r 18 + 28) 4)
    (ptr : DataAccess p.readable (r 18) 8)
    (ex : TextAccess p base body.size)
    (reader : Reader p m base (r 2) guard data (op :: tail).length)
    (view : ScriptRange m data (r 27) (op :: tail))
    (cursor : readLE m (r 2 + 208) 8 = data)
    (script : DisjointRead (r 2) 1744 data (op :: tail).length)
    (safe : DisjointRead (r 2) 1744 guard 8)
    (read : Span p.readable data (op :: tail).length)
    (bad : BtcLean.Script.Token.read op tail = none)
    (empty : Core.Output.Header m (r 2 + 312) 0 0 0) :
    CheckedArrives p ⟨base + 372, r, m⟩ (ReadFailed base data (op :: tail) r m) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, link, it, stop, dst, vec, same, kept⟩ :=
    callReader mapped access aligned refs endAt size ptr ex
  dsimp only at dest link it stop dst vec same kept
  subst pc heap
  have area : GetOp.area rs = slots (r 2) := by
    simp only [GetOp.area, slots, it, dst, kept 2 (by decide) (by decide)]
  have enter : (GetOp.area rs).Entry 112 (base + 0xa50a) coreRV64GetOp m data (rs 11)
      (op :: tail) := by
    rw [area, stop]
    exact ⟨(belowReader _).field 208 8 (by decide), (belowReader _).field 204 4 (by decide),
      DisjointRead.atOffsets _ (by decide), reader.safe, reader.code, reader.script,
      view, cursor⟩
  have cell : GetOp.guardAddress (base + 0xa50a) m = guard := by
    rw [GetOp.guardAddress, BitVec.add_assoc]
    exact reader.cell.2.1
  have space : Core.Output.Space (GetOp.area rs) 112 (rs 13) 0 0 (base + 0xa50a)
      coreRV64GetOp data (op :: tail) := by
    rw [area, vec]
    exact vectorSpace reader write script
  have head : Core.Output.Header m (rs 13) 0 0 (0 + word 0) := by
    rw [vec]
    exact empty
  obtain ⟨perm, hdr⟩ := vectorAccess access write aligned reader read area it dst vec
  have noData : Core.Output.payload (op :: tail) = [] := by
    rw [Core.Output.payload, Scan.read, bad]
  have room : (Core.Output.payload (op :: tail)).length ≤ 0 := by simp [noData]
  have target : Span p.writable 0 (Core.Output.payload (op :: tail)).length := by
    simp [noData, Span]
  have key : Core.Output.Outside (GetOp.area rs) 112 (rs 13) 0 0
      (GetOp.guardAddress (base + 0xa50a) m) 8 := by
    rw [area, vec, cell]
    exact ⟨reader.key.2, safe.storeField 312 24 (by decide), fun _ _ => Nat.zero_le _⟩
  obtain ⟨before, t, steps, _, step, ret, restored, keep, output, result⟩ :=
    GetOp.checked_withRoom enter space head room
      (by rw [area, BitVec.add_assoc]; exact reader.cell.2.2) key perm hdr target
      (by rw [link]; exact Guard.aligned_add ex.1 (by decide))
  rw [area, vec] at keep
  rw [noData, vec] at output
  rw [ReadResult, Scan.read, bad, it, dst] at result
  refine ⟨t, path.trans (steps.tail step), ret.trans link, ?_, keep.empty empty output.1, result⟩
  simp (disch := decide) only [GetOp.Restored, put_apply, ↓reduceIte, link, kept] at restored ⊢
  exact restored

end BtcLean.Impl.ISA.RV64.Eval
