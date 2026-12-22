import BtcLean.Impl.ISA.Core.EmptyVector
import BtcLean.Impl.ISA.RV64.EvalReaderVector

/-!
  # Reading a zero-length token in the linked RV64 interpreter

  The reader accepts an explicit zero length in an unallocated vector.
  The position of the following token depends on the entire length field.

  Checked claims:
  * The checked reader returns the parsed opcode, advances by the token's
    byte size and leaves all three vector pointers null.
  * The caller retains its registers and all reads outside the reader's
    frame and two output references.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base data guard : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {op : UInt8} {tail rest : List UInt8}

/-- Reading a token with no data preserves the null vector and advances
the caller's cursor past the complete encoding. -/
theorem readZeroLength (mapped : Text.Mapped base body m)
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
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest))
    (empty : Core.Output.Header m (r 2 + 312) 0 0 0) :
    CheckedArrives p ⟨base + 372, r, m⟩ (fun t =>
      t.pc = base + 400 ∧ GetOp.Restored (put r 1 (base + 400)) t.regs ∧
      (slots (r 2)).Preserved 112 m t.mem ∧ t.regs 10 = 1 ∧
      readLE t.mem (r 2 + 204) 4 = word op.toNat ∧
      readLE t.mem (r 2 + 208) 8 = data + word (Script.Token.mk op []).byteSize ∧
      Output.Header t.mem (r 2 + 312) 0 0 0) := by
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
    rw [Core.Output.payload, Scan.read, parse]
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
  rw [ReadResult, Scan.read, parse, it, dst] at result
  refine ⟨t, path.trans (steps.tail step), ret.trans link, ?_, keep.empty empty output.1,
    result.1, result.2.1, result.2.2, output.1⟩
  simp (disch := decide) only [GetOp.Restored, put_apply, ↓reduceIte, link, kept] at restored ⊢
  exact restored

end BtcLean.Impl.ISA.RV64.Eval
