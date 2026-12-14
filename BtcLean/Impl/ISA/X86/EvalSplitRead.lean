import BtcLean.Impl.ISA.X86.EvalPayloadSequence

/-!
  # The first x86-64 read on an occupied stack

  A new script resets the opcode position and operation count.
  The stack may already have live slots from an earlier script.
  The reader protects the whole array and its payloads during
  its reached allocation.

  Checked claims:
  * A fresh reader leaves the previous stack intact.
  * The first token lands at the linked dispatch with opcode
    position and operation count zero, independent of depth.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open StackItems (Items Owned withItems)
open Sequence (Point Frame Stack occupied protect inserting)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs err ret canary fn old ptr buf data stop fresh cursor : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes rest program : List UInt8} {token : Script.Token}
  {items : Items} {cap count k n : Nat}

/-- The first read preserves the existing stack, including the entire
array and every earlier payload, while obtaining a separate buffer. -/
theorem readStack
    (env : Inputs p live m r base sp low fs err canary data k)
    (scratch : Span live low 136) (record : Span live (r 9) 40)
    (prior : Appended p live m old count items)
    (pos : 0 < items.length) (room : items.length ≤ count)
    (before : Framed (pending err (r 9) m) heap sp 1848)
    (kept : Kept (occupied live old count items) low sp heap s.mem)
    (reader : DataAllocation (occupied live old count items) p buf cap) :
    Stack p live s.mem old count items buf cap := by
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have stack : Stack p live m old count items buf cap := ⟨pos, room, prior, reader⟩
  apply stack.after reader
  intro a j span gap
  have frame := gap _ _ parent
  exact (kept.external span (gap _ _ scratch) frame).trans ((before _ _ frame).trans
    (pending_read _ ⟨gap _ _ (record.field 36 4 (by decide)),
      gap _ _ (record.field 33 1 (by decide)), fun nz => gap _ _ (env.reserved.status nz).1⟩))

/-- A first reader returning from GetScriptOp has initialized the
entire fixed loop frame while preserving the earlier live set. -/
theorem readFrame
    (env : Inputs p live m r base sp low fs err canary data k)
    (off : (r 2).truncate 32 &&& 64 = 0)
    (first : Allocated p live response base sp low buf token.data.length
      ⟨base, r, f, m, fs⟩ s)
    (before : Framed (pending err (r 9) m) heap sp 1848)
    (exit : ExitFrame p heap base sp fs ret err r)
    (kept : Kept live low sp heap s.mem)
    (refs : References s.mem sp)
    (depth : (readLE s.mem (sp + 96#64) 4).truncate 32 = 0)
    (ops : (readLE s.mem (sp + 100#64) 4).truncate 32 = 0)
    (minimal : (readLE s.mem (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64)
    (last : readLE s.mem (sp + 144#64) 8 = stop)
    (stack : readLE s.mem (sp + 160#64) 8 = r 7)
    (ver : (readLE s.mem (sp + 168#64) 4).truncate 32 = 0) :
    Frame p live r m low sp fs err ret stop s.mem := by
  have slot := kept.slot env.reserved env.copy.depth
  have key := env.copy.key
  refine ⟨exit.kept.after ?_ (kept.external key.1 key.2.2.2.1 exit.safe)
    (slot _ _ (by decide) (by decide) (by decide)), refs, depth, ops,
    minimal.trans off, last, ?_, stack, ver, ?_, ?_, ?_, ?_, ?_⟩
  · intro off lo hi
    exact slot _ _ (by omega) (by omega) (by omega)
  · exact (slot _ _ (by decide) (by decide) (by decide)).trans exit.slot
  · exact (slot _ _ (by decide) (by decide) (by decide)).trans exit.one
  · exact (slot _ _ (by decide) (by decide) (by decide)).trans exit.alt
  · exact (slot _ _ (by decide) (by decide) (by decide)).trans exit.last
  · exact fun _ _ region gap => (kept.external region.1 region.2.1 gap).trans (before _ _ gap)
  unfold Allocated at first
  exact fun image ex span => first.mapped image ex (env.liveText span ex)

end BtcLean.Impl.ISA.X86.Eval.Payload.Split
