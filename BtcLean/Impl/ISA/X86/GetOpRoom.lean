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
  * A supplied map checks every access from the invalid marker to the guard.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base vec buf p stop finish fs : Word} {w : Area} {m heap : Memory}
  {cap size k n : Nat} {op : UInt8} {tail bytes : List UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Reusing a vector needs read access to its header and write access
to its finish pointer and the bytes of the returned payload. -/
structure RoomAccess (perm : Permissions) (w : Area) (vec buf p : Word)
    (bytes : List UInt8) : Prop where
  /-- The script and both output fields are accessible. -/
  parser : ParseAccess perm w p bytes.length
  /-- The reader can inspect the three pointers and update the finish. -/
  header : UserSpan perm.readable vec 24 ∧ UserSpan perm.writable (vec + 8) 8
  /-- The backing allocation can receive every returned byte. -/
  target : UserSpan perm.writable buf (Output.payload bytes).length

/-- At the guard check, all three outputs reflect the parser result and
the existing allocation still holds the data. -/
def WithRoom (base vec buf p fs : Word) (w : Area) (m : Memory)
    (cap : Nat) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 322 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    Output.Frame w m s.mem vec buf cap ∧
    Output.Holds s.mem vec buf (buf + word cap) (Output.payload bytes) ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 0)

/-- The parser checks both stores when advancing past the complete
payload and publishing the opcode under a permission map. -/
theorem writeResultWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (op :: tail).length))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp heap p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields heap heap (p + word (1 + k)) 0xff)
    (opcode : r 14 = word op.toNat) (length : r 15 = word n) (src : r 13 = p + word (1 + k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length) :
    ArrivesWith mode ⟨base + 262, r, f, heap, fs⟩ (AtGuard vec base w fs heap p (op :: tail)) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.1, src, length]
  refine ⟨fun a h => (access a h).advance, ?_⟩
  cases mode with
  | none => exact publishAt _ _ layout held (fields.advance layout.1 _) opcode (push.complete fit)
  | some _ =>
    exact publishAtWithAccess ex (fun a h => (access a h).publish) _ _
      layout held (fields.advance layout.1 _) opcode (push.complete fit)

/-- The reader advances past the entire checked payload and publishes
the decoded opcode before the guard check. -/
theorem writeResult (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp heap p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields heap heap (p + word (1 + k)) 0xff)
    (opcode : r 14 = word op.toNat) (length : r 15 = word n) (src : r 13 = p + word (1 + k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length) :
    Arrives ⟨base + 262, r, f, heap, fs⟩ (AtGuard vec base w fs heap p (op :: tail)) :=
  writeResultWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r f layout held fields opcode length src push fit

private theorem complete {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => RoomAccess a w vec buf p (op :: tail)))
    (s : State)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (space : Output.Space w size vec buf cap base coreAMD64GetOp p (op :: tail))
    (parsed : w.Fields (Output.reset w m vec) heap (p + word (1 + k)) 0xff)
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length)
    (room : (Output.payload (op :: tail)).length ≤ cap)
    (selected : Selected base vec (p + word (1 + k)) buf fs w heap op n cap s)
    (header : Output.Header heap vec buf buf (buf + word cap)) :
    ArrivesWith mode s (WithRoom base vec buf p fs w m cap (op :: tail)) := by
  have frame : Output.Frame w m heap vec buf cap := Output.afterParse parsed.1
  have prior := space.layout layout frame
  obtain ⟨bound, view, total, len⟩ := Output.span prior.2.2.2.2 push fit
  have enough : n ≤ cap := len ▸ room
  have buffer := space.away enough
  have hdr := space.header.away space.room
  have safe := Output.narrow space.separate enough
  have source := (Output.narrow space.bufferScript enough).field (1 + k) n total
  apply continueWithAccess (reuseWithAccess ex
    (fun a h => ⟨(access a h).parser.script.field (1 + k) n total, (access a h).parser.iter⟩)
    (fun a h => ⟨len ▸ (access a h).target, (access a h).header.2⟩)
    s selected prior.2.2.1 (Output.narrow space.bufferCode enough) space.headerCode
    source safe buffer.2.1.flip hdr.2.1.flip parsed.2.1 header bound enough)
  rintro ⟨pc, t, fl, out, seg⟩ ⟨atUpdate, held, fsEq, opcode, length, src, filled⟩
  dsimp only at atUpdate held fsEq opcode length src filled
  subst pc seg
  have updated := frame.afterFill filled enough
  have output : w.Fields out out (p + word (1 + k)) 0xff :=
    ⟨fun _ _ _ => rfl, (filled.read hdr.2.1.flip buffer.2.1.flip).trans parsed.2.1,
      (filled.read hdr.2.2.flip buffer.2.2.flip).trans parsed.2.2⟩
  apply (writeResultWithAccess (fs := fs) ex (fun a h => (access a h).parser)
    t fl (space.layout layout updated) held output opcode length src push fit).mono
  rintro last ⟨guard, kept, seg, writes, result⟩
  have data := (filled.holds safe view push fit).kept hdr (space.away room) writes
  exact ⟨guard, kept, seg, updated.after writes, data, result⟩

/-- With sufficient capacity, the reader reaches the guard with the
Lean result and exact payload. A supplied map checks the whole path. -/
theorem bodyWithAccessAndRoom {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => RoomAccess a w vec buf p bytes))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (space : Output.Space w size vec buf cap base coreAMD64GetOp p bytes)
    (header : Output.Header m vec buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p)
    (last : r 0 = stop) (arg : r 1 = vec) :
    ArrivesWith mode ⟨base + 46, r, f, m, fs⟩ (WithRoom base vec buf p fs w m cap bytes) := by
  have hdr := space.header.away space.room
  have empty := header.reset hdr.2.2
  have parsed : ArrivesWith mode ⟨base + 46, r, f, m, fs⟩
      (Parsed vec base w fs (Output.reset w m vec) p bytes) := by
    cases mode with
    | none =>
      exact parseVector r f layout held cursor last arg space.nonnull hdr
        space.headerCode space.headerScript
    | some _ =>
      exact parseVectorWithAccess ex (fun a h => (access a h).parser)
        (fun a h => (access a h).header) r f layout held cursor last arg
        space.nonnull hdr space.headerCode space.headerScript
  apply continueWithAccess parsed
  rintro t (done | copy)
  · obtain ⟨⟨pc, keep, seg, writes, result⟩, reason⟩ := done
    have noData := Output.noData result (reason.resolve_left space.nonnull)
    refine ArrivesWith.refl ?_ ⟨pc, keep, seg, Output.afterParse writes, ?_, result⟩
    · intro a h
      rw [pc]
      exact ((ex a h).2 322 (by decide +kernel)).1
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
  have picked : ArrivesWith mode ⟨base + 165, a, flags, out, fs⟩
      (Selected base vec (p + word (1 + k)) buf fs w out op n cap) := by
    cases mode with
    | none =>
      exact capacity flags prior.2.2.1 keep fields.2.1 ready space.small bound code src len count
    | some _ =>
      exact capacityWithAccess ex (fun q h => ⟨(access q h).header.1, (access q h).parser.iter⟩)
        flags prior.2.2.1 keep fields.2.1 ready space.small bound code src len count
  apply continueWithAccess picked
  exact fun s selected => complete ex access s layout space fields push fit room selected ready

/-- A separate output allocation large enough for the returned data
suffices for the whole reader body, including every rejection path. -/
theorem bodyWithRoom (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (space : Output.Space w size vec buf cap base coreAMD64GetOp p bytes)
    (header : Output.Header m vec buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p)
    (last : r 0 = stop) (arg : r 1 = vec) :
    Arrives ⟨base + 46, r, f, m, fs⟩ (WithRoom base vec buf p fs w m cap bytes) :=
  bodyWithAccessAndRoom (mode := none) (by simp [Need]) (by simp [Need])
    r f layout space header room held cursor last arg

end BtcLean.Impl.ISA.X86.GetOp
