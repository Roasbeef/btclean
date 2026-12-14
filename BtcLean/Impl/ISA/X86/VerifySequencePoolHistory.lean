import BtcLean.Impl.ISA.X86.VerifySequencePoolInsert
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # Induction over the reached push history

  Along the linked path each completed insertion consumes one token,
  no matter how many bytes encoded its length. The next payload index
  and the reader and array addresses are derived from the actual calls.

  Checked claims:
  * The active script suffix still fits the remaining push bound.
  * All occupied payloads lie below the next slot.
  * Every reached mark has the expected reader, array and allocator count.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t : State} {data stop stack : Word} {h next : Mark}
  {bytes tail rest : List UInt8} {tokens : List Script.Token} {op : UInt8}
  {token : Script.Token}

/-- Up to the first excess item, the outstanding push sequence fits
the remaining budget. The concrete pools agree with the live stack. -/
structure Layout (h : Mark) : Prop where
  /-- The remaining bytes encode legal pushes. -/
  suffix : ∃ more, Spend.PushSequence h.rest more ∧ h.items.length + more.length ≤ 1001
  /-- The recorded depth and resolved slot agree with the reached memory. -/
  counter : Supply h.state.mem h.items.length
  /-- Copied payloads cannot occupy later slots. -/
  earlier : Earlier live h.items
  /-- The temporary reader has its capacity-indexed location. -/
  buffer : h.buf = reader h.cap
  /-- The reader has never needed more than a legal payload. -/
  small : h.cap ≤ 520
  /-- The current stack array is indexed by its capacity. -/
  slots : h.array = headers h.count
  /-- The full array fits the header pool. -/
  bound : h.count ≤ 2000

private theorem initial (start : Supply s.mem 0)
    (seq : Spend.PushSequence bytes tokens) (limit : tokens.length ≤ 1001)
    (via : Initial permissions live respond (0 + coreAMD64EvalScriptBase) move
      sp low data bytes s h) : Layout h := by
  obtain ⟨op, tail, token, rest, buf, array, ptr, entry, copied, state,
    rfl, parse, read, insert, path, _, rfl⟩ := via
  obtain ⟨_, _, more, rfl, eq, _, size, after⟩ := seq.read
  rw [parse, Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨buffer, first⟩ := start.reader size read
  obtain ⟨slots, rfl, body⟩ := first.first insert
  refine ⟨⟨more, after, ?_⟩, body.path path, lower.empty.append (by decide) size,
    buffer, size, slots, (by decide : 1 ≤ 2000)⟩
  simpa [Nat.add_comm] using limit

/-- Any remaining push starts at a legal prior depth and fits the
reader, with the rest accounting for all subsequent payloads. -/
theorem Layout.remaining (layout : Layout h) (input : h.rest = op :: tail)
    (parse : Script.Token.read op tail = some (token, rest)) :
    h.items.length ≤ 1000 ∧ token.data.length ≤ 520 ∧
    ∃ more, Spend.PushSequence rest more ∧ h.items.length + 1 + more.length ≤ 1001 := by
  obtain ⟨_, seq, limit⟩ := layout.suffix
  rw [input] at seq
  obtain ⟨_, _, more, rfl, eq, _, size, after⟩ := seq.read
  rw [parse, Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rw [List.length_cons] at limit
  exact ⟨by omega, size, more, after, by omega⟩

private theorem advance (layout : Layout h)
    (via : Iteration permissions live respond 0 move sp low 0x6000 stack stop h next) :
    Layout next := by
  obtain ⟨op, tail, token, rest, buf, loaded, array, count, ptr, state, input, parse,
    read, insert, rfl⟩ := via
  obtain ⟨depth, size, more, after, room⟩ := layout.remaining input parse
  obtain ⟨buffer, before⟩ := layout.counter.loaded layout.buffer size read
  obtain ⟨slots, bound, rfl, done⟩ := before.added depth layout.bound layout.slots insert
  refine ⟨⟨more, after, ?_⟩, ?_, layout.earlier.append depth size, buffer,
    max_le layout.small size, slots, bound⟩
  · simpa using room
  simpa using done

/-- The concrete layout and remaining budget hold at every reached
position of the original checked interpreter. -/
theorem history (start : Supply s.mem 0)
    (seq : Spend.PushSequence bytes tokens) (limit : tokens.length ≤ 1001)
    (path : History permissions live respond 0 move sp low 0x6000 data stop bytes s h) :
    Layout h := by
  obtain ⟨first, began, steps⟩ := path
  induction steps with
  | refl => exact initial start seq limit began
  | tail _ step ih => exact advance ih step

end BtcLean.Impl.ISA.X86.Verify.SequencePool
