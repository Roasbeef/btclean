import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRead

/-!
  # Invariant for the RV64 interpreter between complete pushes

  Checked claims:
  * The same loop state applies after either reader return.
  * The previous headers and payloads survive replacement of the reader buffer.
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

/-- The index equals the number of items already appended. The
cursor and reader can advance independently before each insertion. -/
structure Current (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (items : Items) (array : Word) (count : Nat)
    (buf : Word) (cap : Nat) (cursor : Word) (s : State) : Prop where
  /-- The caller and position registers have their exact values. -/
  regs : Registers r sp stop items.length s.regs
  /-- The frame and external live data are intact. -/
  frame : Stable p live base sp guard canary r m s.mem
  /-- The caller stack and reader occupy separate storage. -/
  stack : Store p live s.mem (r 10) items array count buf cap
  /-- The reader retains its allocation even if the new data are shorter. -/
  vector : ∃ last, Output.Header s.mem (sp + 312) buf last (buf + word cap)
  /-- The next cursor is recorded in the actual interpreter slot. -/
  cur : readLE s.mem (sp + 208) 8 = cursor
  /-- The live executable images are still mapped. -/
  images : Images p live m s.mem
  /-- The interpreter runs under the base signature version. -/
  version : s.regs 21 = 0

/-- A nonempty suffix is read from exactly the saved cursor. The
interpreter receives the payload in its reader vector and returns
to dispatch without disturbing any existing stack element. -/
theorem Current.read (setup : Setup p live m r bias fn sp guard canary data stop program)
    (prev : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 372)
    (src : Source p live sp stop r m cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest))
    (runtime : ReaderHeap p (protect live items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap token.data.length s) :
    let base := bias + coreRV64EvalScriptBase
    let k := max cap token.data.length
    ∃ dest t, Read p (protect live items array count) response base sp buf cap dest
        token.data.length s t ∧
      t.pc = base + 400 ∧ t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word token.opcode.toNat ∧
      Output.Holds t.mem (sp + 312) dest (dest + word k) token.data ∧
      Current p live base sp guard canary stop r m items array count dest k
        (cursor + word token.byteSize) t := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  obtain ⟨call, path, args⟩ := setup.readerCall prev.frame prev.images prev.regs
  have prog := setup.prog
  have reader := prog.reader
  have env := setup.env
  let base := bias + coreRV64EvalScriptBase
  have ready : Reader p heap base sp guard cursor (op :: tail).length :=
    ⟨prev.images reader.code reader.exec env.reader, reader.exec, reader.safe,
      clearSlots src.low src.safe.1, ⟨by omega, by simpa using src.read.field 0 1 (by simp)⟩,
      reader.read, reader.write, ⟨prev.frame.check.1, prev.frame.check.2.1, reader.cell.2.2⟩,
      reader.key⟩
  have current : Inputs p (protect live items array count) heap base sp guard cursor
      (op :: tail).length :=
    ⟨protectSpan env.caller, protectSpan env.child, env.aligned, protectSpan src.span,
      protectSpan env.key, protectSpan env.reader,
      ⟨protectSpan env.alloc.1, prev.images env.alloc.2.1 env.alloc.2.2 env.alloc.1, env.alloc.2.2⟩,
      ⟨protectSpan env.release.1, prev.images env.release.2.1 env.release.2.2 env.release.1,
        env.release.2.2⟩⟩
  obtain ⟨_, head⟩ := prev.vector
  obtain ⟨dest, t, read, loc, restored, keep, vec, ok, opcode, cur⟩ :=
    readToken args prev.regs.1.1 prev.regs.2.2.2.2 prog.access prog.write prog.aligned
      prog.ready.exec.1 ready (src.after prev.frame.prior) prev.cur src.safe.1
      prog.check.2.2.2.2.2.2.1 src.read current prev.stack.reader head
      (fun large => runtime large call path args) parse
  refine ⟨dest, t, ⟨call, path, args, read⟩, loc, ok, opcode, vec, ?_⟩
  refine ⟨prev.regs.afterRead args restored,
    prev.frame.afterRead setup.copy.site env.caller (keep.prior (fun _ h => .inl (.inl h))),
    prev.stack.afterRead setup.copy.site keep read.buffer, ⟨_, vec.1⟩, cur, ?_,
    versionAfterRead args restored prev.version⟩
  intro a code image ex liveAt
  exact read.mapped (path.mapped (prev.images image ex liveAt) ex.2) ex (protectSpan liveAt)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
