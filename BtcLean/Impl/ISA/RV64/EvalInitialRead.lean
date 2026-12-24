import BtcLean.Impl.ISA.RV64.EvalInitialZero

/-!
  # Reading a key after an empty RV64 signature

  A null vector has no allocation to release. The reader therefore
  uses the same allocation path as the first nonempty push with
  the one occupied header protected.

  Checked claims:
  * The linked reader returns the entire key and preserves the null slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (withRegion)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh array a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t : State} {n : Nat} {token : Script.Token}
  {op : UInt8} {program tail rest : List UInt8}

/-- The key is in the reader. The empty signature still occupies
the original array, separately from the new buffer. -/
structure KeyRead (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (array cursor buf : Word) (token : Script.Token)
    (t : State) : Prop where
  /-- Control is back in EvalScript. -/
  pc : t.pc = base + 400
  /-- The reader succeeded. -/
  ok : t.regs 10 = 1
  /-- The opcode agrees with the independent parser. -/
  opcode : readLE t.mem (sp + 204) 4 = word token.opcode.toNat
  /-- The cursor includes the prefix as well as the key bytes. -/
  cur : readLE t.mem (sp + 208) 8 = cursor + word token.byteSize
  /-- The temporary vector covers the entire key. -/
  key : Output.Holds t.mem (sp + 312) buf (buf + word token.data.length) token.data
  /-- The new storage avoids the occupied header. -/
  fresh : Heap.Fresh (withRegion live array 24) p.readable p.writable 0 0 buf token.data.length
  /-- The caller still owns the original one-element array. -/
  alloc : StackMove.Allocation live p array
  /-- The stack is still full. -/
  header : Output.Header t.mem (r 10) array (array + 24) (array + 24)
  /-- The first element remains null. -/
  empty : Output.Header t.mem array 0 0 0
  /-- The loop position still counts just the signature. -/
  regs : Registers r sp stop 1 t.regs
  /-- The guard and spills remain intact. -/
  frame : Stable p live base sp guard canary r m t.mem
  /-- The executable bytes are unchanged. -/
  images : Images p live m t.mem

/-- Reading a nonempty key after OP_0 invokes the null-vector
allocator exactly once and preserves the first item. -/
theorem AfterZero.readKey (setup : Setup p live m r bias fn sp guard canary data stop program)
    (prev : AfterZero p live (bias + coreRV64EvalScriptBase) sp guard canary stop
      r m array cursor s)
    (src : Source p live sp stop r m cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Payload.Runtime p (withRegion live array 24) response
      (bias + coreRV64EvalScriptBase) sp s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ buf t, Allocated p (withRegion live array 24) response base sp buf token.data.length s t ∧
      KeyRead p live base sp guard canary stop r m array cursor buf token t := by
  obtain ⟨site, rs, heap⟩ := s
  have loc := prev.pc
  dsimp only at loc
  subst site
  have prog := setup.prog
  have reader := prog.reader
  have env := setup.env
  let base := bias + coreRV64EvalScriptBase
  have ready : Reader p heap base sp guard cursor (op :: tail).length :=
    ⟨prev.images reader.code reader.exec env.reader, reader.exec, reader.safe,
      clearSlots src.low src.safe.1, ⟨by omega, by simpa using src.read.field 0 1 (by simp)⟩,
      reader.read, reader.write, ⟨prev.frame.check.1, prev.frame.check.2.1, reader.cell.2.2⟩,
      reader.key⟩
  have extend {a : Word} {n : Nat} (h : Span live a n) :
      Span (withRegion live array 24) a n := h.mono (fun _ b => .inl b)
  have current : Inputs p (withRegion live array 24) heap base sp guard cursor
      (op :: tail).length :=
    ⟨extend env.caller, extend env.child, env.aligned, extend src.span,
      extend env.key, extend env.reader,
      ⟨extend env.alloc.1, prev.images env.alloc.2.1 env.alloc.2.2 env.alloc.1, env.alloc.2.2⟩,
      ⟨extend env.release.1, prev.images env.release.2.1 env.release.2.2 env.release.1,
        env.release.2.2⟩⟩
  have image := prev.images prog.ready.text prog.ready.exec setup.copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have fetch := region_span prog.ready.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  obtain ⟨⟨stack, gp0, tp0, stk0, script, err0⟩, ver, position, active, last⟩ := prev.regs
  dsimp only at stack gp0 tp0 stk0 script err0 ver position active last
  obtain ⟨buf, t, path, site, restored, keep, ok, opcode, next, alloc, vec⟩ :=
    Payload.read (r := rs) code (stack.symm ▸ prog.access) (stack.symm ▸ prog.write)
      (stack.symm ▸ prog.aligned) (stack.symm ▸ prev.frame.refs)
      (by rw [script, last]; exact setup.endAt prev.frame.prior)
      (script.symm ▸ prog.size) (script.symm ▸ prog.ptr) ⟨prog.ready.exec.1, fetch⟩
      (stack.symm ▸ ready) (last.symm ▸ src.after prev.frame.prior) (stack.symm ▸ prev.cur)
      (stack.symm ▸ src.safe.1) (stack.symm ▸ prog.check.2.2.2.2.2.2.1) src.read parse pos
      (stack.symm ▸ prev.reader) (stack.symm ▸ current) (stack.symm ▸ runtime)
  rw [stack] at path keep opcode next vec
  have kept : Kept (withRegion live array 24) sp heap t.mem := keep
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, stk, obj, err, _, _, version, index, flag, _, _, endReg⟩ := restored
  have stackVec := setup.copy.copy.stackVec
  refine ⟨buf, t, path, site, ok, opcode, next, vec, alloc, prev.alloc,
    kept.header (extend stackVec.1) stackVec.2.2.2.2 setup.copy.reserved.away.flip prev.header,
    kept.header (StackItems.regionSpan _ prev.alloc.2.1.1)
      (prev.alloc.apart env.child).flip (prev.alloc.apart env.caller).flip prev.empty,
    ⟨⟨top.trans stack, gp.trans gp0, tp.trans tp0, stk.trans stk0, obj.trans script,
      err.trans err0⟩, version.trans ver, index.trans position, flag.trans active,
      endReg.trans last⟩,
    prev.frame.afterRead setup.copy.site env.caller (kept.prior (fun _ h => .inl h)), ?_⟩
  intro a code image ex span
  exact Numeric.ViaNew.mapped path (prev.images image ex span) ex (extend span)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
