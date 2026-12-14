import BtcLean.Impl.ISA.RV64.EvalPayloadPreserve

/-!
  # Restoring the interpreter after the second reader return

  Checked claims:
  * Reusing the reader allocation preserves all other live reads
    outside the reader's outputs.
  * The second token's result, including failure, arrives back at the
    linked dispatch test with the original first stack item intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out : Memory}
  {base sp guard canary data stop buf fresh ptr : Word}
  {r : Nat → Word} {loop call : State} {op next : UInt8} {tail rest : List UInt8}
  {token : Script.Token} {cap : Nat}

/-- When the entire backing buffer lies outside the original live set,
the reader's stores preserve its original live fields. -/
theorem reusedFields (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (keep : Output.Preserved (slots sp) 112 (sp + 312) buf cap heap out) :
    Kept live sp heap out := by
  intro a k h
  exact keep _ _ ⟨h.2.2.1, h.2.2.2.1, reader.apart h.1⟩

/-- State at the interpreter's second reader result test. The reader
payload and capacity may now differ from the first stack item. -/
def ReadBack (p : Permissions) (live : Word → Prop)
    (base sp guard canary cursor stop buf fresh ptr : Word)
    (cap : Nat) (r : Nat → Word) (bytes suffix : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = base + 400 ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧ t.regs 23 = 1 ∧
  t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧
  readLE t.mem (sp + 336) 8 = 0 ∧ readLE t.mem (sp + 344) 8 = 0 ∧
  ReadResult suffix cursor (readLE t.mem (sp + 208) 8) (readLE t.mem (sp + 204) 4) (t.regs 10) ∧
  Output.Holds t.mem (sp + 312) buf (buf + word cap) (Output.payload suffix) ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh ptr (ptr + word bytes.length) bytes ∧
  CopiedReads live r sp m t.mem ∧ Canary p t.mem base sp guard canary r ∧
  ∃ saved, Saved saved sp canary r ∧ ∀ off : Word, 1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
    readLE t.mem (sp + off) 8 = readLE saved (sp + off) 8

/-- The interpreter recovers the same registers and protected frame
after either reusing or replacing the backing buffer. -/
theorem Following.recover {t : State} {old : Word}
    (state : Following p live base sp guard canary (data + word token.byteSize) stop
      old fresh ptr r token.data m loop)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (args : ReaderCall base loop.regs loop.mem call)
    (addr : t.pc = base + 400) (restored : GetOp.Restored call.regs t.regs)
    (fields : Kept live sp loop.mem t.mem)
    (vector : Output.Holds t.mem (sp + 312) buf (buf + word cap) (Output.payload (next :: rest)))
    (result : ReadResult (next :: rest) (data + word token.byteSize)
      (readLE t.mem (sp + 208) 8) (readLE t.mem (sp + 204) 4) (t.regs 10))
    (stack : Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds t.mem fresh ptr (ptr + word token.data.length) token.data)
    (kept : CopiedReads live r sp m t.mem) :
    ReadBack p live base sp guard canary (data + word token.byteSize) stop buf fresh ptr cap
      r token.data (next :: rest) m t := by
  obtain ⟨_, ⟨top, gp, tp, obj, script, err⟩, ver, idx, active, last, refs, depth, count,
    minimal, _, alt, endAlt, _, _, _, _, check, saved, save, words⟩ := state
  obtain ⟨_, st, g, th, _, stk, loc, status, _, _, version, pos, flag, _, _, endReg⟩ := restored
  have slot := fields.slot env.caller
  have held := args.2.2.2.2.2.2.2
  obtain ⟨rd, value, gap, sep, valid, key, outside, away⟩ := check
  refine ⟨addr, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, fields.refs env.caller refs,
    (slot _ (by decide) (by decide) (by decide)).trans depth,
    (slot _ (by decide) (by decide) (by decide)).trans count,
    (slot _ (by decide) (by decide) (by decide)).trans minimal,
    (slot _ (by decide) (by decide) (by decide)).trans alt,
    (slot _ (by decide) (by decide) (by decide)).trans endAlt,
    result, vector, stack, item, kept,
    ⟨rd, (fields.external copy.cell prog.reader.cell.2.2 gap).trans value, gap, sep, valid,
      (fields.external env.key prog.reader.key.2.1 outside).trans key, outside, away⟩,
    saved, save, fun off lo hi => (slot off hi (by omega) (by omega)).trans (words off lo hi)⟩
  all_goals
    simp (disch := decide) only [st, g, th, stk, loc, status, version, pos, flag, endReg,
      held, top, gp, tp, obj, script, err, ver, idx, active, last]

/-- A fitting second token leaves the capacity equal to the
length of the first token's payload. -/
def Again (p : Permissions) (live : Word → Prop)
    (base sp guard canary cursor stop buf fresh ptr : Word)
    (r : Nat → Word) (bytes suffix : List UInt8) (m : Memory) (t : State) : Prop :=
  ReadBack p live base sp guard canary cursor stop buf fresh ptr bytes.length r bytes suffix m t

/-- If the second payload fits, the reader returns with both the new
read result and the first stack element, the same operation count,
guard, saved words and original caller's protected reads. -/
theorem Following.readFits
    (state : Following p live base sp guard canary (data + word token.byteSize) stop
      buf fresh ptr r token.data m loop)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (readable : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (view : ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest))
    (args : ReaderCall base loop.regs loop.mem call)
    (code : Text.Mapped call.pc coreRV64GetOp call.mem)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf token.data.length)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) fresh)
      p.readable p.writable 0 0 ptr token.data.length)
    (room : (Output.payload (next :: rest)).length ≤ token.data.length) :
    Returns p call (Again p live base sp guard canary (data + word token.byteSize) stop
      buf fresh ptr r token.data (next :: rest) m) := by
  obtain ⟨before, t, path, ret, step, addr, restored, keep, vector, result⟩ :=
    state.reuse prog env readable parse view args code reader room
  have original := state
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, header, elem, effects, _⟩ := original
  obtain ⟨stack, item⟩ := reusedStack copy reader alloc storage header elem keep
  exact ⟨before, t, path, ret, step, state.recover prog env copy args addr restored
    (reusedFields reader keep) vector result stack item (effects.reused reader keep)⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
