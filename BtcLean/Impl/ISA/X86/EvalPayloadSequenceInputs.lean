import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRead

/-!
  # x86-64 sequence storage at the insertion dispatch

  The reader capacity stays live throughout either copy. The old
  array and caller scratch are independent of the complete reader.

  Checked claims:
  * The saved reader and caller supply all growth requirements.
  * With room left, the same state permits the in-place insertion.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

variable {program : List UInt8} {h : Mark} {dest : Word}

/-- Full capacity makes the current vector a valid source for the
checked growth helper, with all prior payloads kept live. -/
theorem Point.full
    (state : Point p live r m low sp fs err ret stop array items.length items buf cap
      (bias + coreAMD64EvalScriptBase + 533) cursor n bytes s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (small : items.length ≤ 1000)
    (size : 0 < bytes.length ∧ bytes.length ≤ 520 ∧ bytes.length ≤ cap) :
    FullInputs p (inserting live buf cap items) s.mem bias sp low fs canary (r 7)
      array buf items.length cap bytes := by
  have next : Inputs p (inserting live buf cap items) s.mem r
      (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend fun _ h => .inl (.inl h)
  have space := state.storage.stored.2.1.withReader state.storage.stored.2.2 state.storage.reader
  have read : UserSpan p.readable buf cap := space.2.2.1.2.1
  have hdr := state.frame
  refine ⟨hdr.mapped prog.ready.text prog.ready.exec env.reserved.image, prog.ready.exec,
    next.reserved.image, next.copy, ?_, ⟨prog.access, prog.write, next.reserved.frame,
      next.reserved.away⟩, hdr.stack, hdr.refs.2.2, hdr.minimal, ⟨hdr.alt, hdr.endAlt⟩,
    state.head, space.2.1, ⟨state.storage.depth, small⟩, state.reader, size,
    ⟨?_, StackItems.prior _ (bufferLive space.2.2), (space.2.2.apart env.copy.frame).flip,
      (space.2.2.apart env.copy.output.1).flip⟩⟩
  · rw [show bias + coreAMD64SizedDeleteBase =
        GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
      simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact next.release
  simpa using read.field 0 bytes.length (by simpa using size.2.2)

/-- The reader and existing array have disjoint storage and the caller
provides the live, aligned link slot used by both spare-path calls. -/
theorem Point.spare
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (bias + coreAMD64EvalScriptBase + 533) cursor n bytes s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (small : items.length ≤ 1000) (room : items.length < count)
    (size : 0 < bytes.length ∧ bytes.length ≤ 520 ∧ bytes.length ≤ cap) :
    SpareInputs p (inserting live buf cap items) s.mem bias sp (r 7) array buf
      items.length count cap bytes := by
  have space := state.storage.stored.2.1.withReader state.storage.stored.2.2 state.storage.reader
  have next : Inputs p (inserting live buf cap items) s.mem r
      (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend fun _ h => .inl (.inl h)
  have res := env.copy
  have hdr := state.frame
  have span : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have link : Span live (sp - 8) 8 := by
    rw [linkAt res.depth]
    exact res.frame.field 112 8 (by decide)
  have alloc := res.alloc.mapped
  have entry := res.entry
  rw [show bias + coreAMD64EvalScriptBase + 1094 + -0x677e6 + 0x33d460 =
      bias + coreAMD64OperatorNewBase by simp only [BitVec.add_assoc]; rfl] at alloc entry
  refine ⟨hdr.mapped prog.ready.text prog.ready.exec env.reserved.image, prog.ready.exec,
    next.reserved.image, alloc, entry,
    ⟨prog.access, prog.write, span.mono fun _ h => .inl (.inl h)⟩,
    ⟨?_, ?_, link.mono (fun _ h => .inl (.inl h)), ?_⟩,
    ⟨res.output.2.1, res.output.2.2.1, next.copy.output.1,
      Output.narrow next.reserved.away.flip (by decide), linkAway res.depth res.output.2.2.2⟩,
    hdr.stack, hdr.minimal, ⟨hdr.alt, hdr.endAlt⟩, state.head, space.2.1,
    ⟨state.storage.depth, small⟩, room, state.reader, size,
    ⟨space.2.2.1.2.1, StackItems.prior _ (bufferLive space.2.2), (space.2.2.apart span).flip,
      (space.2.2.apart res.output.1).flip, (space.2.2.apart link).flip⟩⟩
  · rw [linkAt res.depth]
    exact res.read.field 112 8 (by decide)
  · rw [linkAt res.depth]
    exact res.write.field 112 8 (by decide)
  rw [linkAt res.depth, BitVec.toNat_add]
  change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
  have := res.aligned
  omega

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
