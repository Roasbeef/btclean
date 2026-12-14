import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSpill

/-!
  # Liveness at a spare insertion with allocator saves

  The reader's frame is dead before the allocation. Its in-scope
  payload and all prior stack payloads lie elsewhere.

  Checked claims:
  * The earlier in-place insertion theorem applies with two save slots released.
  * Releasing the two slots preserves ownership and all array contents.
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


/-- Allocator spills respect all live storage for either initial stack. -/
theorem allowSpillsAt
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (env : Spare.Layout p (retain live items buf cap) heap base regs array buf n count cap bytes)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (top : regs 2 = sp) (dst : regs 9 = r 10) :
    Spare.Layout p (during (retain live items buf cap) sp) heap base
      regs array buf n count cap bytes := by
  have gap := copy.copy.inv.2.2
  rw [BitVec.add_assoc base] at gap
  refine ⟨env.image, env.exec, duringSpan env.code (writableApart copy.copy.write env.exec.2),
    env.alloc, env.entry, env.inverse, env.table, duringSpan env.constant gap,
    duringSpan env.frame (by rw [top]; exact belowReader _), env.access, env.aligned,
    env.off, env.alt, env.last, duringSpan env.stack ?_, env.read, env.write, env.sa,
    env.outside, env.stackHeader, StackItems.restrictFresh env.block (fun _ h => h.1),
    env.nonempty, env.depth, env.room, duringSpan env.source (reader.apart copy.copy.frame).flip,
    env.separate, env.readable, env.fits, env.reader⟩
  rw [dst]
  exact copy.copy.stackVec.2.2.2.2

/-- The stack, reader and referenced constants remain available
when the payload allocator overwrites its two save slots. -/
theorem allowSpills
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (env : Spare.Layout p (retain live items buf cap) heap base regs array buf n count cap bytes)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (top : regs 2 = sp) (dst : regs 9 = r 10) :
    Spare.Layout p (during (retain live items buf cap) sp) heap base
      regs array buf n count cap bytes :=
  allowSpillsAt copy.site env reader top dst

private theorem outsideItems (owned : Owned live p.readable p.writable items)
    (frame : Span live (sp + -112) 112) :
    during (withItems live items) sp = withItems (during live sp) items := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx | item, safe⟩
    · exact .inl ⟨hx, safe⟩
    exact .inr item
  rintro (hx | ⟨⟨ptr, bytes⟩, member, inside⟩)
  · exact ⟨.inl hx.1, hx.2⟩
  have keep := duringSpan (owned.span member) ((owned.fresh member).apart frame).flip
  have same := keep.2 _ inside
  dsimp only at same
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm ptr, BitVec.sub_add_cancel] at same
  exact same

/-- The stack keeps the new item and every prior payload. Allocation
freshness still excludes all live bytes, including allocator saves. -/
theorem appendDuring
    (result : Spare.Result (during (withItems live items) sp) regs array buf ptr
      items.length count cap bytes m out)
    (contents : Contents m array items) (owned : Owned live p.readable p.writable items)
    (frame : Span live (sp + -112) 112) (stack : Span live (regs 9) 24)
    (away : DisjointRead (sp + -112) 112 (regs 9) 24) (pos : 0 < bytes.length)
    (slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * count))
    (data : Heap.Fresh (withBuffer (withItems live items) array (24 * count))
      p.readable p.writable 0 0 ptr bytes.length) :
    Appended p live out array count (items ++ [(ptr, bytes)]) := by
  rw [outsideItems owned frame] at result
  have sub : ∀ x, during live sp x → live x := fun _ h => h.1
  have placed := result.appendItems contents (owned.restrict sub) (duringSpan stack away) pos
    (StackItems.restrictFresh slots fun _ => StackItems.mono sub)
    (StackItems.restrictFresh data fun _ hx => hx.imp_left (StackItems.mono sub))
  exact ⟨placed.1, owned.appendWithArray pos slots data⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
