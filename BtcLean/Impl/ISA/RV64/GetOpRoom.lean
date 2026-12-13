import BtcLean.Impl.ISA.RV64.GetOpClear
import BtcLean.Impl.ISA.RV64.GetOpReuse
import BtcLean.Impl.ISA.Core.Space

/-!
  # The RV64 reader body with sufficient output capacity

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
  * A supplied map checks each access from the marker to the guard.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec buf p stop finish : Word} {w : Area} {m heap : Memory}
  {initial : Nat → Word} {cap size k n : Nat} {op : UInt8} {tail bytes : List UInt8}

/-- The vector parser can read and update its header. Only the bytes
of the returned payload have to be writable in the original allocation. -/
structure RoomAccess (perm : Permissions) (w : Area) (vec buf p : Word)
    (bytes : List UInt8) : Prop where
  /-- Script, cursor and scratch accesses are allowed. -/
  parser : ParseAccess perm w p bytes.length
  /-- The header is aligned and accessible. -/
  header : Span perm.readable vec 24 ∧ Span perm.writable vec 24 ∧ vec.toNat % 8 = 0
  /-- The existing buffer can receive the returned bytes. -/
  target : Span perm.writable buf (Output.payload bytes).length

/-- At the guard check, all three outputs reflect the parser result and
the existing allocation still holds the data. -/
def WithRoom (base vec buf p : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (cap : Nat) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 222 ∧ HeldAt vec w initial s.regs ∧
    Output.Frame w m s.mem vec buf cap ∧
    Output.Holds s.mem vec buf (buf + word cap) (Output.payload bytes) ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 10)

/-- The final iterator store advances past the complete payload. Both
output stores respect the supplied permission map. -/
theorem writeResultWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (op :: tail).length))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp heap p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields heap heap (p + word (1 + k)) 0xff)
    (opcode : r 19 = word op.toNat) (length : r 20 = word n) (src : r 9 = p + word (1 + k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length) :
    ArrivesWith mode ⟨base + 182, r, heap⟩ (AtGuard vec base w initial heap p (op :: tail)) := by
  have hm := layout.2.2.1
  rv_block hm
  rw [held.2.1, src, length]
  refine ⟨fun a h => (access a h).advance, ?_⟩
  cases mode with
  | none => exact publishAt _ layout held (fields.advance layout.1 _) opcode (push.complete fit)
  | some a =>
    exact publishAtWithAccess ex (Need.some.mpr (access a rfl).publish) _ layout held
      (fields.advance layout.1 _) opcode (push.complete fit)

/-- The reader advances past the entire checked payload and publishes
the decoded opcode before the guard check. -/
theorem writeResult (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp heap p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields heap heap (p + word (1 + k)) 0xff)
    (opcode : r 19 = word op.toNat) (length : r 20 = word n) (src : r 9 = p + word (1 + k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length) :
    Arrives ⟨base + 182, r, heap⟩ (AtGuard vec base w initial heap p (op :: tail)) :=
  writeResultWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r layout held fields opcode length src push fit

private theorem complete {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => RoomAccess a w vec buf p (op :: tail)))
    (s : State)
    (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (space : Output.Space w size vec buf cap base coreRV64GetOp p (op :: tail))
    (parsed : w.Fields (Output.reset w m vec) heap (p + word (1 + k)) 0xff)
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length)
    (room : (Output.payload (op :: tail)).length ≤ cap)
    (selected : Selected base vec (p + word (1 + k)) buf w initial heap op n cap s)
    (header : Output.Header heap vec buf buf (buf + word cap)) :
    ArrivesWith mode s (WithRoom base vec buf p w initial m cap (op :: tail)) := by
  have frame : Output.Frame w m heap vec buf cap := Output.afterParse parsed.1
  have prior := space.layout layout frame
  obtain ⟨bound, view, total, len⟩ := Output.span prior.2.2.2.2 push fit
  have enough : n ≤ cap := len ▸ room
  have buffer := space.away enough
  have hdr := space.header.away space.room
  have safe := Output.narrow space.separate enough
  have source := (Output.narrow space.bufferScript enough).field (1 + k) n total
  obtain ⟨⟨pc, t, out⟩, steps, atUpdate, held, opcode, length, src, filled⟩ :=
    reuseWithAccess s selected ex
      (fun a h => ⟨(access a h).parser.script.field (1 + k) n total, (access a h).parser.iter⟩)
      (fun a h => ⟨len ▸ (access a h).target, Spend.rvSlot (access a h).header.2.1
        (access a h).header.2.2 (by decide) (by decide) (by decide)⟩)
      prior.2.2.1 (Output.narrow space.bufferCode enough) space.headerCode
      source safe buffer.2.1.flip parsed.2.1 header bound enough
  dsimp only at atUpdate held opcode length src filled
  subst pc
  have updated := frame.afterFill filled enough
  have output : w.Fields out out (p + word (1 + k)) 0xff :=
    ⟨fun _ _ _ => rfl, (filled.read hdr.2.1.flip buffer.2.1.flip).trans parsed.2.1,
      (filled.read hdr.2.2.flip buffer.2.2.flip).trans parsed.2.2⟩
  obtain ⟨last, path, guard, kept, writes, result⟩ :=
    writeResultWithAccess ex (fun a h => (access a h).parser)
      t (space.layout layout updated) held output opcode length src push fit
  have data := (filled.holds safe view push fit).kept hdr (space.away room) writes
  exact ⟨last, steps.trans path, guard, kept, updated.after writes, data, result⟩

/-- When the payload fits, the reader reaches the guard with the token,
exact data and cursor. A supplied map checks the entire body. -/
theorem bodyWithAccessAndRoom {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => RoomAccess a w vec buf p bytes))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (space : Output.Space w size vec buf cap base coreRV64GetOp p bytes)
    (header : Output.Header m vec buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (held : HeldAt vec w initial (put r 8 (r 10))) (cursor : readLE m w.iter 8 = p)
    (last : r 11 = stop) (marker : r 15 = 0xff) :
    ArrivesWith mode ⟨base + 40, r, m⟩ (WithRoom base vec buf p w initial m cap bytes) := by
  have hdr := space.header.away space.room
  have empty := header.reset hdr.2.2
  have parsed : ArrivesWith mode ⟨base + 40, r, m⟩
      (Parsed vec base w initial (Output.reset w m vec) p bytes) := by
    cases mode with
    | none =>
      exact parseVector r layout held cursor last marker space.nonnull hdr
        space.headerCode space.headerScript
    | some a =>
      exact parseVectorWithAccess ex (Need.some.mpr (access a rfl).parser)
        (Need.some.mpr (access a rfl).header) r layout held cursor last marker space.nonnull hdr
        space.headerCode space.headerScript
  obtain ⟨t, steps, done | copy⟩ := parsed
  · obtain ⟨⟨pc, keep, writes, result⟩, reason⟩ := done
    have noData := Output.noData result (reason.resolve_left space.nonnull)
    refine ⟨t, steps, pc, keep, Output.afterParse writes, ?_, result⟩
    rw [noData]
    have still := empty.kept hdr writes
    exact ⟨by simpa [word] using still, fun _ hi => by simp at hi⟩
  obtain ⟨pc, a, out⟩ := t
  obtain ⟨_, atLoad, keep, op, tail, k, n, rfl, _, push, fit,
    fields, code, src, len, count⟩ := copy
  dsimp only at atLoad keep fields code src len count
  subst pc
  have frame : Output.Frame w m out vec buf cap := Output.afterParse fields.1
  have prior := space.layout layout frame
  have bound := (Output.span prior.2.2.2.2 push fit).1
  have ready := empty.kept hdr fields.1
  have picked : ArrivesWith mode ⟨base + 118, a, out⟩
      (Selected base vec (p + word (1 + k)) buf w initial out op n cap) := by
    cases mode with
    | none => exact capacity prior.2.2.1 keep fields.2.1 ready space.small bound code src len count
    | some perm =>
      obtain ⟨parser, head, _⟩ := access perm rfl
      exact capacityWithAccess prior.2.2.1 ex (Need.some.mpr ⟨head.1, head.2.2, parser.iter⟩)
        keep fields.2.1 ready space.small bound code src len count
  obtain ⟨s, path, selected⟩ := picked
  obtain ⟨u, rest, result⟩ := complete ex access s layout space fields push fit room selected ready
  exact ⟨u, steps.trans (path.trans rest), result⟩

/-- A separate output allocation large enough for the returned data
suffices for the whole reader body, including every rejection path. -/
theorem bodyWithRoom (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (space : Output.Space w size vec buf cap base coreRV64GetOp p bytes)
    (header : Output.Header m vec buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (held : HeldAt vec w initial (put r 8 (r 10))) (cursor : readLE m w.iter 8 = p)
    (last : r 11 = stop) (marker : r 15 = 0xff) :
    Arrives ⟨base + 40, r, m⟩ (WithRoom base vec buf p w initial m cap bytes) :=
  bodyWithAccessAndRoom (mode := none) (by simp [Need]) (by simp [Need])
    r layout space header room held cursor last marker

end BtcLean.Impl.ISA.RV64.GetOp
