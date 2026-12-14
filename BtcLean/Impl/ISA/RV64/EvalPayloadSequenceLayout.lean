import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePosition

/-!
  # The RV64 interpreter's stack and reader before dispatch

  Checked claims:
  * Reader and opcode temporaries can use the same growth helper.
  * The occupied stack fills the helper's input contract at capacity.
  * When room remains, the same stack supplies the in-place branch.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The insertion protects the current reader and all older payloads.
The existing array may be released after a complete relocation. -/
def retain (live : Word → Prop) (items : Items) (buf : Word) (cap : Nat) : Word → Prop :=
  withItems (withRegion live buf cap) items

/-- Every caller span remains live during insertion. -/
theorem retainedSpan (span : Span live a n) :
    Span (retain live items buf cap) a n :=
  span.mono fun _ h => .inl (.inl h)

/-- The active interpreter supplies the linked growth helper's
inputs for any aligned source vector kept outside the scratch
area and stack header. The return address may vary by opcode. -/
theorem Context.growthAt
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (kept : CopiedReads live r sp m heap) (images : Images p live m heap)
    (check : Canary p heap (bias + coreRV64EvalScriptBase) sp guard canary r)
    (top : regs 2 = sp) (link : regs 1 &&& ~~~1 = regs 1)
    (dst : regs 10 = r 10) (point : regs 11 = array + word (24 * items.length))
    (source : Span live (regs 12) 24 ∧ Span p.readable (regs 12) 24 ∧
      (regs 12).toNat % 8 = 0 ∧ DisjointRead (sp + -112) 112 (regs 12) 24 ∧
      DisjointRead (r 10) 24 (regs 12) 24)
    (header : Output.Header heap (r 10) array (array + word (24 * items.length))
      (array + word (24 * items.length)))
    (slots : Heap.Fresh (retain live items buf cap) p.readable p.writable 0 0 array
      (24 * items.length))
    (pos : 0 < items.length) (small : items.length ≤ 1000) :
    StackCopy.GrowthInputs p (retain live items buf cap) heap regs
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112) guard canary array items.length := by
  have b := setup.copy.copy
  have tables := setup.tables
  let base := bias + coreRV64EvalScriptBase
  have factor : Span live (base + -0x4b752 + 0x2f6bca#64) coreRV64InverseThree.size := by
    rw [BitVec.add_assoc]
    exact setup.copy.factor
  have gap : DisjointRead (r 10) 24 (base + -0x4b752 + 0x2f6bca#64)
      coreRV64InverseThree.size := by
    rw [BitVec.add_assoc]
    exact setup.copy.reserved.factor
  have release := setup.env.release
  rw [deleteAt, show base + 0x20e1ae = base + -0x4b752 + 0x259900 by
    rw [BitVec.add_assoc base]; rfl] at release
  have cell := check.2.1
  have value := check.2.2.2.2.2.1
  refine ⟨⟨retainedSpan b.code.span, b.code.apart, images b.code.mapped b.exec b.code.span⟩,
    ⟨retainedSpan b.alloc.span, b.alloc.apart, images b.alloc.mapped b.entry b.alloc.span⟩,
    ⟨retainedSpan release.1, writableApart b.write release.2.2.2,
      images release.2.1 release.2.2 release.1⟩,
    b.exec, b.entry, release.2.2, ⟨top.trans b.stack, link, b.aligned⟩,
    ⟨retainedSpan b.frame, b.read, b.write⟩,
    ⟨b.cell.1, ?_, b.cell.2.2⟩, ?_,
    ⟨kept.mapped factor b.inv.2.2 setup.copy.inv gap b.inv.1, b.inv.2⟩,
    ⟨kept.mapped setup.maximum b.maximum.2.2 setup.copy.maximum tables.maximum b.maximum.1,
      b.maximum.2⟩,
    ⟨⟨retainedSpan tables.overflow.span, tables.overflow.apart,
      kept.mapped tables.overflow.span tables.overflow.apart tables.safe tables.away
        tables.overflow.mapped⟩, tables.access⟩,
    ?_, ?_, ⟨?_, point⟩, slots, pos, small⟩
  · rw [BitVec.add_assoc]
    exact cell
  · rw [dst]
    exact ⟨retainedSpan b.key.1, b.key.2.1, value, b.key.2.2.2⟩
  · rw [dst]
    exact ⟨retainedSpan b.stackVec.1, b.stackVec.2⟩
  · rw [dst]
    exact ⟨retainedSpan source.1, source.2⟩
  · rw [dst]
    exact header

/-- Growth only depends on the occupied slots and the live frame,
regardless of how many slots came from the earlier script. -/
theorem Position.growth
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j) (small : items.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    StackCopy.GrowthInputs p (retain live items buf cap) s.mem
      (Full.arguments base s.regs array items.length)
      (base + -0x4b752) (s.regs 2 + -112) guard canary array items.length := by
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  have slots := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  dsimp only
  rw [top]
  refine setup.growthAt h.frame.prior h.images h.frame.check top setup.copy.copy.link
    dst rfl ?_ h.stack.header slots.2.1 h.stack.pos small
  simp only [Full.arguments, top]
  exact setup.copy.copy.source

/-- The growth resources follow from the live caller and its interpreter-entry
inputs. The synthetic arguments contain only values recovered at the call. -/
theorem Current.growth
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s) (small : items.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    StackCopy.GrowthInputs p (retain live items buf cap) s.mem
      (Full.arguments base s.regs array items.length)
      (base + -0x4b752) (s.regs 2 + -112) guard canary array items.length :=
  h.position.growth setup.context small

/-- The live frame, old slots and decoded bytes supply a full-stack
insertion at any opcode position. -/
theorem Position.full
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j) (small : items.length ≤ 1000)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) bytes)
    (fits : bytes.length ≤ cap) :
    Full.Layout p (retain live items buf cap) s.mem (bias + coreRV64EvalScriptBase)
      guard canary s.regs array buf items.length cap bytes := by
  have code := setup.prog.ready
  have b := setup.copy
  have space := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have span := StackItems.regionSpan live space.2.2.2.1.1
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  refine ⟨h.images code.text code.exec b.reserved.image, code.exec, retainedSpan b.reserved.image,
    h.growth setup small, retainedSpan b.factor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    StackItems.prior _ span, ?_, ?_, ?_, fits, ?_⟩
  all_goals try simp only [top, dst]
  · exact b.reserved.factor
  · exact retainedSpan setup.env.caller
  · exact setup.prog.access
  · exact h.frame.refs
  · exact b.reserved.away
  · exact h.frame.minimal
  · exact h.frame.alt
  · exact h.frame.last
  · exact (space.2.2.apart setup.env.child).flip
  · exact (space.2.2.apart b.copy.stackVec.1).flip
  · simpa using space.2.2.1.2.1.field 0 bytes.length (by simpa using fits)
  · exact vec

/-- The active reader and the complete frame satisfy all requirements
of a full stack insertion for this exact payload. -/
theorem Current.full
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s) (small : items.length ≤ 1000)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) bytes)
    (fits : bytes.length ≤ cap) :
    Full.Layout p (retain live items buf cap) s.mem (bias + coreRV64EvalScriptBase)
      guard canary s.regs array buf items.length cap bytes :=
  h.position.full setup.context small vec fits

/-- A spare insertion uses the occupied count regardless of the opcode index. -/
theorem Position.spare
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j) (small : items.length ≤ 1000) (room : items.length < count)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) bytes)
    (fits : bytes.length ≤ cap) :
    Spare.Layout p (retain live items buf cap) s.mem (bias + coreRV64EvalScriptBase)
      s.regs array buf items.length count cap bytes := by
  have code := setup.prog.ready
  have b := setup.copy
  have stack := b.copy.stackVec
  have space := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have span := StackItems.regionSpan live space.2.2.2.1.1
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  have inv := b.copy.inv
  have gap := b.inv
  have alloc := h.images b.copy.alloc.mapped b.copy.entry b.copy.alloc.span
  have entry := b.copy.entry
  let base := bias + coreRV64EvalScriptBase
  rw [BitVec.add_assoc base] at inv alloc entry gap
  refine ⟨h.images code.text code.exec b.reserved.image, code.exec, retainedSpan b.reserved.image,
    alloc, entry, h.frame.prior.mapped b.factor inv.2.2 gap b.reserved.factor inv.1,
    inv.2.1, retainedSpan b.factor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    space.2.1, h.stack.pos, small, room, StackItems.prior _ span, ?_, ?_, fits, ?_⟩
  all_goals try simp only [top, dst]
  · exact retainedSpan setup.env.caller
  · exact setup.prog.access
  · exact callerAligned setup.env.aligned
  · exact h.frame.minimal
  · exact h.frame.alt
  · exact h.frame.last
  · exact retainedSpan stack.1
  · exact stack.2.1
  · exact stack.2.2.1
  · exact stack.2.2.2.1
  · exact b.reserved.away
  · exact h.stack.header
  · exact (space.2.2.apart stack.1).flip
  · simpa using space.2.2.1.2.1.field 0 bytes.length (by simpa using fits)
  · exact vec

/-- The same resources also permit the in-place path. Its new
allocation cannot overlap any unoccupied slot in the backing array. -/
theorem Current.spare
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s) (small : items.length ≤ 1000) (room : items.length < count)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) bytes)
    (fits : bytes.length ≤ cap) :
    Spare.Layout p (retain live items buf cap) s.mem (bias + coreRV64EvalScriptBase)
      s.regs array buf items.length count cap bytes :=
  h.position.spare setup.context small room vec fits

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
