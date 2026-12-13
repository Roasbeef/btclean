import BtcLean.Impl.ISA.X86.GetOpClear
import BtcLean.Impl.ISA.X86.GetOpReuse
import BtcLean.Impl.ISA.Core.Space

/-!
  # The x86-64 reader body with sufficient output capacity

  Combine parsing, capacity selection, byte copying and publication
  of the decoded opcode. The capacity hypothesis depends only on the
  token data, so it imposes no lower bound on rejected reads.

  Checked claims:
  * From the invalid opcode store the reader reaches the guard with
    the correct iterator, opcode and result for any represented range
    with sufficient capacity.
  * The vector contains exactly the payload returned by Token.read
    or is empty on failure. The allocation remains the same.
  * Reads outside the outputs and scratch area retain their values.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec buf p stop finish fs : Word} {w : Area} {m heap : Memory}
  {cap size k n : Nat} {op : UInt8} {tail bytes : List UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- At the guard check, all three outputs reflect the parser result and
the existing allocation still holds the data. -/
def WithRoom (base vec buf p fs : Word) (w : Area) (m : Memory)
    (cap : Nat) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 322 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    Output.Frame w m s.mem vec buf cap ∧
    Output.Holds s.mem vec buf (buf + word cap) (Output.payload bytes) ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 0)

/-- The reader advances past the entire checked payload and publishes
the decoded opcode before the guard check. -/
theorem writeResult (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp heap p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields heap heap (p + word (1 + k)) 0xff)
    (opcode : r 14 = word op.toNat) (length : r 15 = word n) (src : r 13 = p + word (1 + k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length) :
    Arrives ⟨base + 262, r, f, heap, fs⟩ (AtGuard vec base w fs heap p (op :: tail)) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.1, src, length]
  exact publishAt _ _ layout held (fields.advance layout.1 _) opcode (push.complete fit)

private theorem complete (s : State)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (space : Output.Space w size vec buf cap base coreAMD64GetOp p (op :: tail))
    (parsed : w.Fields (Output.reset w m vec) heap (p + word (1 + k)) 0xff)
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length)
    (room : (Output.payload (op :: tail)).length ≤ cap)
    (selected : Selected base vec (p + word (1 + k)) buf fs w heap op n cap s)
    (header : Output.Header heap vec buf buf (buf + word cap)) :
    Arrives s (WithRoom base vec buf p fs w m cap (op :: tail)) := by
  have frame : Output.Frame w m heap vec buf cap := Output.afterParse parsed.1
  have prior := space.layout layout frame
  obtain ⟨bound, view, total, len⟩ := Output.span prior.2.2.2.2 push fit
  have enough : n ≤ cap := len ▸ room
  have buffer := space.away enough
  have hdr := space.header.away space.room
  have safe := Output.narrow space.separate enough
  have source := (Output.narrow space.bufferScript enough).field (1 + k) n total
  obtain ⟨⟨pc, t, fl, out, seg⟩, steps, atUpdate, held, fsEq, opcode, length, src, filled⟩ :=
    reuse s selected prior.2.2.1 (Output.narrow space.bufferCode enough) space.headerCode
      source safe buffer.2.1.flip hdr.2.1.flip parsed.2.1 header bound enough
  dsimp only at atUpdate held fsEq opcode length src filled
  subst pc seg
  have updated := frame.afterFill filled enough
  have output : w.Fields out out (p + word (1 + k)) 0xff :=
    ⟨fun _ _ _ => rfl, (filled.read hdr.2.1.flip buffer.2.1.flip).trans parsed.2.1,
      (filled.read hdr.2.2.flip buffer.2.2.flip).trans parsed.2.2⟩
  obtain ⟨last, path, guard, kept, seg, writes, result⟩ :=
    writeResult (fs := fs) t fl (space.layout layout updated) held output opcode length src push fit
  have data := (filled.holds safe view push fit).kept hdr (space.away room) writes
  exact ⟨last, steps.trans path, guard, kept, seg, updated.after writes, data, result⟩

/-- A separate output allocation large enough for the returned data
suffices for the whole reader body, including every rejection path. -/
theorem bodyWithRoom (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (space : Output.Space w size vec buf cap base coreAMD64GetOp p bytes)
    (header : Output.Header m vec buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p)
    (last : r 0 = stop) (arg : r 1 = vec) :
    Arrives ⟨base + 46, r, f, m, fs⟩ (WithRoom base vec buf p fs w m cap bytes) := by
  have hdr := space.header.away space.room
  have empty := header.reset hdr.2.2
  obtain ⟨t, steps, done | copy⟩ :=
    parseVector (fs := fs) r f layout held cursor last arg space.nonnull hdr
      space.headerCode space.headerScript
  · obtain ⟨⟨pc, keep, seg, writes, result⟩, reason⟩ := done
    have noData := Output.noData result (reason.resolve_left space.nonnull)
    refine ⟨t, steps, pc, keep, seg, Output.afterParse writes, ?_, result⟩
    rw [noData]
    have still := empty.kept hdr writes
    exact ⟨by simpa [word] using still, fun _ hi => by simp at hi⟩
  obtain ⟨pc, a, flags, out, seg⟩ := t
  obtain ⟨_, atLoad, keep, fsEq, op, tail, k, n, rfl, _, push, fit,
    fields, code, src, len, count⟩ := copy
  dsimp only at atLoad keep fsEq fields code src len count
  subst pc seg
  have frame : Output.Frame w m out vec buf cap := Output.afterParse fields.1
  have prior := space.layout layout frame
  have bound := (Output.span prior.2.2.2.2 push fit).1
  have ready := empty.kept hdr fields.1
  obtain ⟨s, path, selected⟩ :=
    capacity (fs := fs) flags prior.2.2.1 keep fields.2.1 ready space.small bound code src len count
  obtain ⟨u, rest, result⟩ := complete s layout space fields push fit room selected ready
  exact ⟨u, steps.trans (path.trans rest), result⟩

end BtcLean.Impl.ISA.X86.GetOp
