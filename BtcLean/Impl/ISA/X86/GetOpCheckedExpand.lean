import BtcLean.Impl.ISA.X86.GetOpRoom
import BtcLean.Impl.ISA.X86.GetOpCheckedGrowth
import BtcLean.Impl.ISA.Core.VectorFlow

/-!
  # Checked publication of a growing push on x86-64

  The size of the parsed token data decides whether a new allocation
  is needed. A failed read or non-push cannot require one. A growing
  push uses the mapped allocator entries and both caller continuations.

  Checked claims:
  * When capacity is insufficient the reader reaches the guard check
    with the correct cursor, opcode, success result and token data.
  * The data occupy a separate allocation of the requested size. Live
    reads outside all caller stores retain their original values.
  * The checked path identifies the new pointer in the published header.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {live : Word → Prop} {perm : Permissions} {ptr : Word} {respond : State → Option State}
  {start s : State} {w : Area} {base vec p stop old finish fs : Word}
  {m saved heap : Memory} {size cap n k : Nat} {op : UInt8} {bytes tail : List UInt8}

/-- The guard check sees all three results and a fresh allocation holding
the entire parsed payload. -/
def ExpandedAt (perm : Permissions) (live : Word → Prop) (base vec p old ptr fs : Word)
    (w : Area) (saved : Memory) (cap : Nat) (bytes : List UInt8)
    (s : State) : Prop :=
  s.pc = base + 322 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    Output.Kept live w (w.sp - 8) 24 vec old cap saved s.mem ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 0) ∧
    Heap.Fresh live (UserPermit perm.readable) (UserPermit perm.writable) old cap ptr
      (Output.payload bytes).length ∧
    Output.Holds s.mem vec ptr (ptr + word (Output.payload bytes).length) (Output.payload bytes)

private theorem publishChecked (ex : UserSpan perm.executable base coreAMD64GetOp.size)
    (access : ParseAccess perm w p (op :: tail).length)
    (layout : w.Layout base coreAMD64GetOp saved p stop (op :: tail))
    (space : Output.Space w size vec old cap base coreAMD64GetOp p (op :: tail))
    (safe : Output.Live live w size (w.sp - 8) 24 vec p (op :: tail).length)
    (reader : Heap.Image live (w.sp - 8) 24 saved base coreAMD64GetOp)
    (parsed : w.Fields (Output.reset w saved vec) heap (p + word (1 + k)) 0xff)
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length)
    (grown : GrownAt perm live base vec (p + word (1 + k)) old ptr fs
      w heap op n cap s) :
    CheckedArrives perm s
      (ExpandedAt perm live base vec p old ptr fs w saved cap (op :: tail)) := by
  obtain ⟨pc, r, flags, mem, seg⟩ := s
  obtain ⟨atUpdate, held, segment, opcode, length, source, out, fresh, keep,
    data, writes⟩ := grown
  dsimp only at atUpdate held segment opcode length source writes
  subst pc mem seg
  have prior : Output.Frame w saved heap vec old cap := Output.afterParse parsed.1
  have before := space.layout layout prior
  obtain ⟨_, view, _, count⟩ := Output.span before.2.2.2.2 push fit
  have stores := Output.installed prior keep ptr n
  have now := stores.layout space safe reader layout
  have header := space.header.away space.room
  have fields := safe.fields header keep parsed ptr n
  obtain ⟨canonical, t, path, guard, kept, fsOk, last, result⟩ :=
    writeResultWithAccess (mode := some perm) (fs := fs) (Need.some.mpr ex)
      (Need.some.mpr access) r flags now held fields opcode length source push fit
  have heldData := Output.grown_data view push fit (fresh.apart safe.header).flip data
  have apart := safe.away space.room fresh
  refine ⟨canonical, t, path, guard, kept, fsOk, stores.after last, result, ?_⟩
  rw [count]
  exact ⟨fresh, heldData.kept header (by rw [count]; exact apart) last⟩

/-- If the parsed payload exceeds capacity, a reached parsing result
continues through a fresh allocation and any old buffer release to the
guard with all three parser outputs. -/
theorem checkedExpand
    (runtime : Allocator respond live (UserPermit perm.readable) (UserPermit perm.writable)
      base w.sp old cap start)
    (path : CheckedTrace perm start s) (access : ParseAccess perm w p bytes.length)
    (buffer : BufferAccess perm base w.sp vec)
    (parsed : Parsed vec base w fs (Output.reset w saved vec) p bytes s)
    (layout : w.Layout base coreAMD64GetOp saved p stop bytes)
    (space : Output.Space w size vec old cap base coreAMD64GetOp p bytes)
    (safe : Output.Live live w size (w.sp - 8) 24 vec p bytes.length)
    (header : Output.Header saved vec old finish (old + word cap))
    (large : cap < (Output.payload bytes).length)
    (frame : Framed m saved w.sp size) (links : Links live base w.sp m)
    (newSafe : Output.Outside w size vec old cap (newPC base) coreAMD64OperatorNew.size)
    (delSafe : Output.Outside w size vec old cap (deletePC base) coreAMD64SizedDelete.size) :
    ∃ t ptr, ViaGrowth perm live respond base w.sp old cap ptr (Output.payload bytes).length
        start t ∧ ExpandedAt perm live base vec p old ptr fs w saved cap bytes t := by
  rcases parsed with done | copy
  · have noData := Output.noData done.1.2.2.2.2 (done.2.resolve_left space.nonnull)
    simp [noData] at large
  obtain ⟨pc, r, flags, out, seg⟩ := s
  obtain ⟨_, atLoad, held, fsEq, op, tail, k, n, rfl, _, push, fit,
    fields, code, src, len, count⟩ := copy
  dsimp only at atLoad held fsEq fields code src len count
  subst pc seg
  have changes : Output.Frame w saved out vec old cap := Output.afterParse fields.1
  have prior := space.layout layout changes
  obtain ⟨bound, _, total, dataLen⟩ := Output.span prior.2.2.2.2 push fit
  rw [dataLen] at large
  have hdr := (header.reset (space.header.away space.room).2.2).kept
    (space.header.away space.room) fields.1
  have reader : Heap.Image live (w.sp - 8) 24 saved base coreAMD64GetOp :=
    ⟨links.reader.span, links.reader.apart, layout.2.2.1⟩
  have current : Links live base w.sp out :=
    ⟨⟨reader.span, reader.apart, prior.2.2.1⟩, space.image frame changes links.alloc newSafe,
      space.image frame changes links.release delSafe, links.slots⟩
  obtain ⟨_, u, picked, selected⟩ :=
    capacityWithAccess (mode := some perm) (fs := fs) (Need.some.mpr buffer.text)
      (Need.some.mpr ⟨buffer.header.1, access.iter⟩)
      flags prior.2.2.1 held fields.2.1 hdr space.small bound code src len count
  obtain ⟨v, ptr, grown, ready⟩ :=
    checkedGrowth runtime (path.trans picked) current buffer
      (access.script.field (1 + k) n total) access.iter selected hdr fields.2.1
      (safe.script.field (1 + k) n total) safe.header safe.cursor
      (safe.scriptSafe.field (1 + k) n total) safe.headerSafe safe.cursorSafe
      space.headerCode space.header.2.1.flip large bound
  obtain ⟨_, t, rest, result⟩ :=
    publishChecked buffer.text access layout space safe reader fields push fit ready
  refine ⟨t, ptr, ?_, result⟩
  rw [dataLen]
  exact grown.append rest

end BtcLean.Impl.ISA.X86.GetOp
