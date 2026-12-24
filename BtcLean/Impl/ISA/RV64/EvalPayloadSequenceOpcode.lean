import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceInsert
import BtcLean.Impl.ISA.RV64.EvalOpcode

/-!
  # The first operation after a run of RV64 pushes

  A P2PK script pushes a key and then runs OP_CHECKSIG. This module takes
  the interpreter from the loop entry after any run of pushes to the
  handler of the next opcode. The stack may hold items from an earlier
  script.

  Checked claims:
  * The reader returns the opcode without data and keeps its own buffer.
  * The dispatcher charges the first operation and selects the handler from
    the linked table. Nothing else in memory changes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias base fn sp guard canary data stop cursor buf array : Word}
  {r : Nat → Word} {m heap : Memory} {s : State} {cap count j : Nat}
  {op : UInt8} {program rest : List UInt8} {items : Items}

/-- The linked jump table is loaded and separate from every write of the
interpreter before it dispatches an opcode. -/
structure Table (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp : Word) : Prop where
  /-- The table holds the linked handler offsets. -/
  image : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m
  /-- The allocator preserves the table. -/
  span : Span live (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The helper frame does not overlap it. -/
  low : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- Neither the interpreter frame nor its outputs overlap it. -/
  safe : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The stack header does not overlap it. -/
  stack : DisjointRead (r 10) 24 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- Every entry is an aligned readable word. -/
  read : ∀ i ≤ 107, DataAccess p.readable (base + 1318 + 0x365c6e#64 + word (4 * i)) 4

/-- The table is still loaded at any later point of the push loop. -/
theorem Table.after (h : Table p live m r base sp) (keep : CopiedReads live r sp m heap) :
    Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch heap :=
  keep.mapped h.span h.low h.safe h.stack h.image

/-- An opcode without data leaves the stack and the reader's allocation
alone. Only the cursor moves. -/
theorem Position.readOpcode
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (obj : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (away : DisjointRead (r 10) 24 (r 11) 32)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 372)
    (src : Source p live sp stop r m cursor (op :: rest))
    (parse : Script.Token.read op rest = some (⟨op, []⟩, rest)) :
    let base := bias + coreRV64EvalScriptBase
    Returns p s (fun t =>
      t.pc = base + 400 ∧ t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word op.toNat ∧
      Output.Holds t.mem (sp + 312) buf (buf + word cap) [] ∧
      Position p live base sp guard canary stop r m items array count buf cap
        (cursor + 1) t j) := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have prog := ctx.prog
  have reader := prog.reader
  have env := ctx.env
  let base := bias + coreRV64EvalScriptBase
  have keep := h.frame.prior
  have same := keep.field obj low prog.object away
  have ptr : readLE heap (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using same 0 8 (by decide)
  have storage : Storage heap (r 11) data program.length := by
    unfold Storage
    erw [ptr, same 28 4 (by decide)]
    exact prog.storage
  have whole : Source p live sp stop r m data program :=
    ⟨prog.view, env.script, ctx.readable, reader.script.1, prog.script, ctx.away⟩
  have endAt := storage.endAt (whole.after keep)
  have image := h.images prog.ready.text prog.ready.exec ctx.copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have fetch := region_span prog.ready.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  have top := h.regs.1.1
  have script := h.regs.1.2.2.2.2.1
  have last := h.regs.2.2.2.2
  obtain ⟨call, path, args⟩ :=
    callReader code (top.symm ▸ prog.access) (top.symm ▸ prog.aligned)
      (top.symm ▸ h.frame.refs) (by rw [script, last]; exact endAt)
      (script.symm ▸ prog.size) (script.symm ▸ prog.ptr) ⟨prog.ready.exec.1, fetch⟩
  have ready : Reader p heap base sp guard cursor (op :: rest).length :=
    ⟨h.images reader.code reader.exec env.reader, reader.exec, reader.safe,
      clearSlots src.low src.safe.1, ⟨by omega, by simpa using src.read.field 0 1 (by simp)⟩,
      reader.read, reader.write, ⟨h.frame.check.1, h.frame.check.2.1, reader.cell.2.2⟩,
      reader.key⟩
  obtain ⟨finish, head⟩ := h.vector
  have empty : Output.payload (op :: rest) = [] := by
    rw [Output.payload, Scan.read, parse]
  obtain ⟨before, t, run, ret, step, loc, restored, kept, vec, result⟩ :=
    readAgain (p := p) (live := protect live items array count) args top last prog.access
      prog.write prog.aligned prog.ready.exec.1 ready (src.after keep) h.cur src.safe.1
      prog.check.2.2.2.2.2.2.1 src.read (protectSpan env.caller) (protectSpan env.child)
      (protectSpan src.span) (protectSpan env.key) h.stack.reader head
      (by rw [empty]; exact Nat.zero_le _)
  have all := reusedFields h.stack.reader kept
  rw [empty] at vec
  have len : (Script.Token.mk op []).byteSize = 1 := by
    have consumed := (Script.Token.read_consumes parse).2.2.2
    simp only [List.length_cons] at consumed
    omega
  rw [ReadResult, Scan.read, parse] at result
  obtain ⟨ok, opcode, advance⟩ := result
  rw [len] at advance
  refine ⟨before, t, path.trans run, ret, step, loc, ok, opcode, vec,
    h.regs.afterRead args restored,
    h.frame.afterRead ctx.copy env.caller (all.prior fun _ h => .inl (.inl h)),
    h.stack.afterRead ctx.copy all h.stack.reader, ⟨_, vec.1⟩, advance, ?_,
    versionAfterRead args restored h.version⟩
  intro a code image ex span
  have pass : CheckedTrace p _ t := (path.trans run).tail step
  exact pass.mapped (h.images image ex span) ex.2

/-- The dispatcher charges the first operation of this script and jumps to
the handler that the linked table names. -/
theorem Position.dispatch
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (table : Table p live m r (bias + coreRV64EvalScriptBase) sp)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word op.toNat)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) [])
    (high : 96 < op.toNat) (ordinary : op.toNat ≠ 171) :
    CheckedArrives p s (fun t =>
      t.pc = bias + coreRV64EvalScriptBase + chargedOffset op ∧
      t.mem = charged s.mem sp 0 ∧ DispatchRegs op 0 s.regs t.regs) := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have prog := ctx.prog
  obtain ⟨_, _, _, _, held⟩ := h.frame.constants
  have top : rs 2 = sp := h.regs.1.1
  dsimp only at ok opcode vec
  have none : (readLE heap (rs 2 + 320) 8 - readLE heap (rs 2 + 312) 8).toNat ≤ 520 := by
    have last := vec.1.2.1
    rw [BitVec.add_assoc sp] at last
    rw [top, vec.1.1, show readLE heap (sp + 320) 8 = buf + word 0 from last]
    simp [word]
  obtain ⟨t, path, target, mem, regs⟩ :=
    dispatchOpcode (r := rs) (op := op) (count := 0)
      (h.images prog.ready.text prog.ready.exec ctx.copy.reserved.image) prog.ready.exec
      (top.symm ▸ prog.ready.safe) (table.after h.frame.prior)
      (top.symm ▸ table.safe.1) (fun _ _ le => table.read _ le)
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned) ok h.regs.2.1
      h.regs.2.2.2.1 none (top.symm ▸ opcode) (fun h => absurd h ordinary)
      (top.symm ▸ held.mask) (top.symm ▸ h.frame.count) (by decide)
  refine ⟨t, path, ?_, ?_, regs⟩
  · rw [target, opcodeOffset, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by decide)]
  rw [mem, ite_eq_left high, top]

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
