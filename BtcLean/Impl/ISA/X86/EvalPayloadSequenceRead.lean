import BtcLean.Impl.ISA.X86.EvalPayloadSequenceReader

/-!
  # Returning from a later x86-64 reader call

  Reusing the buffer changes its contents and end pointer. Replacing it
  can release the old storage. Neither action changes the represented
  stack or the pending caller state.

  Checked claims:
  * A complete next push reaches +533 with its exact opcode and data,
    all prior payloads, unchanged position and the advanced byte cursor.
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

/-- The reader outputs leave every prior item, the main stack, the caller
and the current iteration number intact. -/
theorem afterRead
    (state : Point p live r m low sp fs err ret stop h.array h.count h.items h.buf h.cap
      (base + 490) h.cursor h.items.length h.bytes loop)
    (env : Inputs p live m r base sp low fs err canary data k)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (path : CheckedTrace p loop call)
    (run : SecondPath p (occupied live h.array h.count h.items) response base sp low
      h.buf h.cap dest token.data.length call t)
    (site : t.pc = base + 533) (seg : t.fsBase = fs) (regs : Live sp (r 6) t.regs)
    (keep : ReadKeeps (occupied live h.array h.count h.items) low sp loop.mem t.mem)
    (yes : t.regs 0 = 1)
    (opcode : readLE t.mem (sp + 180#64) 4 = word token.opcode.toNat)
    (cursor : readLE t.mem (sp + 184#64) 8 = h.cursor + word token.byteSize)
    (fresh : DataAllocation (occupied live h.array h.count h.items) p dest
      (max h.cap token.data.length))
    (vec : Output.Holds t.mem (sp + 288#64) dest (dest + word (max h.cap token.data.length))
      token.data) :
    Decoded p live r m base sp low fs err ret stop h dest token t := by
  have kept : Kept live low sp loop.mem t.mem :=
    fun _ _ span gap => keep _ _ (span.mono fun _ x => .inl (.inl x))
      (gap.storeField 16 120 (by decide))
  have same := kept.slot env.reserved env.copy.depth
  have key := env.copy.key
  have main := env.copy.output
  have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  refine ⟨⟨site, seg, regs, ?_, ?_, ?_, vec, cursor, ?_, ?_⟩, yes, opcode⟩
  · apply state.frame.after (fun _ _ fits _ => same _ _ fits)
      (kept.external key.1 key.2.2.2.1 safe) (fun _ _ span => kept.external span.1 span.2.1)
    intro a code image exec span
    have text := env.liveText span exec
    exact run.mapped (preserve path image exec) exec
      (text.mono fun _ h => ⟨.inl (.inl h.1), h.2⟩)
  · exact state.storage.after fresh fun _ _ span gap =>
      keep.external span (gap _ _ env.copy.frame) (gap _ _ parent)
  · exact state.head.after fun i hi =>
      kept.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) (outside.field i 8 hi)
  · rw [same _ _ (by decide) (by decide) (by decide), state.position]
  rw [same _ _ (by decide) (by decide) (by decide), state.active]

/-- A checked reentry and read reach the interpreter's success dispatch
with the recorded reader path and a buffer sized for this token. -/
theorem Current.load
    (state : Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program tokens)
    (prefixRun : History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h)
    (remaining : Suffix data program h.cursor (op :: tail))
    (pending : h.rest = op :: tail)
    (parse : Script.Token.read op tail = some (token, rest)) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ dest t, Loaded p live response base sp low fs stop h dest token.data.length t ∧
      Decoded p live r m base sp low fs err ret stop h dest token t := by
  obtain ⟨_, view, _⟩ := remaining.ready state.1.frame prog env object
  obtain ⟨loop, advance, point⟩ := state.1.advance env prog state.2 view.live
  have pos := state.1.storage.depth
  rw [Nat.sub_add_cancel pos] at point
  obtain ⟨endAt, script, nextEnv, reader, safe⟩ := remaining.ready point.frame prog env object
  obtain ⟨_, call, path, args⟩ := point.invoke prog
    (point.frame.mapped prog.ready.text prog.ready.exec env.reserved.image) endAt script reader
  have invoke : Invoke p (bias + coreAMD64EvalScriptBase) sp fs stop h call :=
    ⟨loop, advance, point.site, path, by rw [pending]; exact args⟩
  have growth := runtime.growth h call prefixRun state invoke
  rw [pending] at growth
  obtain ⟨dest, t, run, site, seg, regs, keep, yes, opcode, cursor, fresh, vec⟩ :=
    readToken args path (nextEnv.extend (fun _ h => .inl (.inl h))) reader script
      prog.access prog.write safe prog.caller.2.1 (prog.ready.exec.2 533 (by decide +kernel)).1
      point.storage.reader growth point.regs parse
  exact ⟨dest, t, ⟨call, invoke, run, site⟩,
    afterRead point env prog.caller.2.1 path run site seg regs keep yes opcode cursor fresh vec⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
