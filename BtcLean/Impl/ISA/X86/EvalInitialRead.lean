import BtcLean.Impl.ISA.X86.EvalInitialAdvance
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRead

/-!
  # The public key read following an empty x86-64 signature

  The reader vector is null. Reading the nonempty push takes the
  first-allocation path even though the stack already owns one header.

  Checked claims:
  * The real reader obtains the public key in a fresh allocation.
  * The null signature and its occupied header survive the call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

/-- The second successful reader call leaves the actual key in the
reader vector and the original empty signature in its own slot. -/
structure KeyRead (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (base low sp fs err ret stop array cursor buf : Word)
    (token : Script.Token) (t : State) : Prop where
  /-- Execution resumes at the successful reader dispatch. -/
  pc : t.pc = base + 533
  /-- The thread base is unchanged. -/
  tls : t.fsBase = fs
  /-- The caller's stack and script registers are live. -/
  regs : Live sp (r 6) t.regs
  /-- All fixed caller fields and code survive the allocation. -/
  frame : Frame p live r m low sp fs err ret stop t.mem
  /-- The first header remains the only slot in the main stack. -/
  alloc : StackMove.Allocation live p array
  /-- The main stack is full. -/
  head : Output.Header t.mem (r 7) array (array + 24) (array + 24)
  /-- The occupied signature slot remains null. -/
  empty : Output.Header t.mem array 0 0 0
  /-- The reader now owns exactly the key's bytes. -/
  fresh : DataAllocation (withRegion live array 24) p buf token.data.length
  /-- The temporary vector holds the original key payload. -/
  reader : Output.Holds t.mem (sp + 288#64) buf (buf + word token.data.length) token.data
  /-- The cursor has consumed the full key token. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor + word token.byteSize
  /-- The interpreter is still evaluating this active branch. -/
  active : (readLE t.mem (sp + 112#64) 4).truncate 32 = -1
  /-- The reader reports success through RAX. -/
  yes : t.regs 0 = 1
  /-- The opcode field holds the key's original length form. -/
  opcode : readLE t.mem (sp + 180#64) 4 = word token.opcode.toNat

/-- A nonempty push following OP_0 allocates a reader buffer for
the given key, preserving the occupied null slot and caller frame. -/
theorem AfterZero.readKey
    (state : AfterZero p live r m low sp fs err ret stop array (base + 490) cursor loop)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (env : Inputs p live m r base sp low fs err canary data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (child : Span live low 136)
    (remaining : Suffix data program cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : Payload.Runtime p (withRegion live array 24) response base sp low loop) :
    ∃ buf t, Allocated p (withRegion live array 24) response base sp low
      buf token.data.length loop t ∧
      KeyRead p live r m base low sp fs err ret stop array cursor buf token t := by
  obtain ⟨pc, rs, flags, out, seg⟩ := loop
  obtain ⟨addr, tls, ⟨top, bp, script⟩, frame, alloc, head, empty, reader, iter, active⟩ := state
  dsimp only at addr tls top bp script frame head empty reader iter active
  subst pc seg
  obtain ⟨endAt, view, next, ready, gap⟩ := remaining.ready frame prog env object
  have image := frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  have mapped := region_mapped image 0 2048
  have ex := region_span prog.ready.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at mapped ex
  have extended := next.extend (more := withRegion live array 24) fun _ h => .inl h
  obtain ⟨buf, t, run, got⟩ :=
    Payload.read (f := flags) mapped prog.access prog.write top bp frame.refs
      (by rw [script]; exact endAt) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) ex ready view iter gap prog.caller.2.1 parse pos
      (by omega) reader extended runtime
  rw [script] at got
  obtain ⟨place, thread, regs, keep, success, code, cursor, fresh, vec⟩ := got
  have kept : Kept live low sp out t.mem :=
    fun _ _ span => keep _ _ (span.mono fun _ h => .inl h)
  have same := kept.slot env.reserved env.copy.depth
  have main := env.copy.output
  have key := env.copy.key
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have slots : DataAllocation live p array 24 := alloc
  have owned := StackItems.regionSpan live (le_of_lt slots.2.2.2.1)
  refine ⟨buf, t, run, place, thread, regs, ?_, alloc, ?_, ?_, fresh, vec, cursor, ?_,
    success, code⟩
  · apply frame.after (fun _ _ fits _ => same _ _ fits)
      (kept.external key.1 key.2.2.2.1 prog.caller.2.1)
      (fun _ _ span => kept.external span.1 span.2.1)
    intro a text img exec span
    exact Numeric.ViaNew.mapped run img exec (extended.liveText (span.mono fun _ h => .inl h) exec)
  · have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
    exact head.after fun i hi =>
      kept.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) (outside.field i 8 hi)
  · exact empty.after fun i hi =>
      keep.external (owned.field i 8 hi) ((slots.apart child).flip.field i 8 hi)
        ((slots.apart parent).flip.field i 8 hi)
  rw [same _ _ (by decide) (by decide) (by decide), active]

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
