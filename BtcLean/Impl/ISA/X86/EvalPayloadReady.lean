import BtcLean.Impl.ISA.X86.EvalPayloadSetup
import BtcLean.Impl.ISA.X86.EvalPayloadDispatch

/-!
  # A complete push from the linked x86-64 interpreter to insertion

  The script can have an arbitrary suffix. The cursor identifies
  that suffix and the temporary vector owns all the push data.

  Checked claims:
  * The linked entry reaches the actual first stack copy call.
  * Both vector headers, the pushed return address, the payload
    and the saved interpreter fields have their required values.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

open Numeric (pushLink pushLink_read handler_eq)

/-- The argument registers and exact live state at the stack copy call. -/
def Ready (p : Permissions) (live : Word → Prop)
    (base sp low fs err canary ret data stop buf : Word)
    (token : Script.Token) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 1094 + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
  readLE t.mem (low + 128#64) 8 = base + 1094 + 1017 ∧
  t.regs 5 = sp + 1840 ∧ t.regs 3 = r 7 ∧ t.regs 7 = r 7 ∧ t.regs 6 = 0 ∧
  t.regs 2 = sp + 288#64 ∧ t.regs 12 = r 6 ∧
  (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
  (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
  readLE t.mem (sp + 144#64) 8 = stop ∧
  readLE t.mem (sp + 184#64) 8 = data + word token.byteSize ∧
  Output.Header t.mem (r 7) 0 0 0 ∧
  Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 buf token.data.length ∧
  Output.Holds t.mem (t.regs 2) buf (buf + word token.data.length) token.data ∧
  StackCopy.Inputs p live t.mem t.regs (base + 1094 + -0x677e6) (low + 16) fs canary ∧
  ∃ heap, Framed (pending err (r 9) m) heap sp 1848 ∧ ExitFrame p heap base sp fs ret err r ∧
    Kept live low sp heap t.mem

/-- The loop needs both counters, the three reader references,
the policy bit, the main stack pointer and the base version. -/
def SavedLoop (r : Nat → Word) (sp : Word) (m : Memory) : Prop :=
  Counters sp m ∧ References m sp ∧
  (readLE m (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64 ∧
  readLE m (sp + 160#64) 8 = r 7 ∧ (readLE m (sp + 168#64) 4).truncate 32 = 0

/-- The first push reaches the linked insertion with both counters
still zero and the saved fields for the next iteration intact. -/
theorem readyWithCounters (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response base sp low ⟨base, r, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ t ∧
      SavedLoop r sp t.mem ∧
      Ready p live base sp low fs err canary ret data stop buf token r m t := by
  obtain ⟨buf, ⟨pc, rs, flags, mem, seg⟩, path, counters, heap, ⟨site, thread, ⟨top, bp, obj⟩, keep,
      success, opcode, next, fresh, vec⟩, before, exit, zero, active, minimal, last, ptr,
      ver, refs⟩ :=
    firstWithCounters prog env small parse pos runtime
  dsimp only at site thread top bp obj keep success opcode next vec zero active minimal last ptr
  dsimp only at ver refs
  dsimp only at counters
  subst pc seg
  have resources := env.resources path before keep exit.safe prog.caller.2.2.1
  unfold Allocated at path
  have image := path.mapped prog.ready.text prog.ready.exec
    (env.liveText env.reserved.image prog.ready.exec)
  have init := stackEmpty env before keep empty apart
  obtain ⟨_, ⟨addr, mid, g, out, tls⟩, run, dest, key, cur, saved, stack, dst, position, src,
      script, eq⟩ := call (f := flags) image exit.exec exit.access resources top bp success
        ver active opcode (push parse pos) vec size (minimal.trans off) ptr refs.2.2 init
  dsimp only at dest key cur saved stack dst position src script eq
  subst addr tls out
  have handler := region_span exit.exec
    (show 1094 + 1190 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← handler_eq] at handler
  have inputs := Eval.Copy.layout resources env.reserved exit.access handler cur dst position src
  have same (i j : Nat) (hi : i + j ≤ 1856) :=
    pushLink_read (link := base + 1094 + 1017) ((above resources.depth).field i j hi) mem
  refine ⟨buf, _, path.append run, ?_, rfl, rfl, cur, ?_, saved, stack, dst, position, src,
    script.trans obj, ?_, ?_, (same 144 8 (by decide)).trans last,
    (same 184 8 (by decide)).trans next, ?_, fresh, ?_, inputs, heap, before, exit, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (congrArg (BitVec.truncate 32) (same 100 4 (by decide))).trans counters.1
    · exact (congrArg (BitVec.truncate 32) (same 108 4 (by decide))).trans counters.2
    · exact (same 120 8 (by decide)).trans refs.1
    · exact (same 128 8 (by decide)).trans refs.2.1
    · exact (same 136 8 (by decide)).trans refs.2.2
    · exact (congrArg (BitVec.truncate 32) (same 68 4 (by decide))).trans minimal
    · exact (same 160 8 (by decide)).trans ptr
    · exact (congrArg (BitVec.truncate 32) (same 168 4 (by decide))).trans ver
  · exact Scan.read_eight ..
  · exact (congrArg (BitVec.truncate 32) (same 96 4 (by decide))).trans zero
  · exact (congrArg (BitVec.truncate 32) (same 112 4 (by decide))).trans active
  · exact init.after fun i hi => pushLink_read (resources.output.2.2.2.field i 8 hi) _
  · dsimp only
    rw [src]
    exact payloadAfter resources.depth resources.frame fresh vec
  intro a j span gap it marked hdr
  exact (pushLink_read gap _).trans (keep _ _ span gap it marked hdr)

/-- The initial null stack and the payload returned by the reader
become the actual destination and source of a checked insertion call. -/
theorem ready (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response base sp low ⟨base, r, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ t ∧
      Ready p live base sp low fs err canary ret data stop buf token r m t := by
  obtain ⟨buf, t, path, _, state⟩ :=
    readyWithCounters prog env empty apart small off parse pos size runtime
  exact ⟨buf, t, path, state⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
