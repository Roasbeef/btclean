import BtcLean.Impl.ISA.RV64.VerifyKeyHashReaderStack

/-!
  # Reusing the RV64 Core reader for non-push opcodes

  GetScriptOp sees the previous twenty-byte capacity and clears
  the vector length. It needs no replacement and returns through
  the same checked link for either remaining opcode.

  Checked claims:
  * The linked reader restores the base version in s5.
  * The reader consumes one opcode and leaves the stack and capacity intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
  {op : UInt8} {tail : List UInt8}

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reading a single opcode with no data retires the linked
reader return, advances one byte and clears the vector length.
The heap does not need to answer another allocation request. -/
theorem Active.read (state : Active hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 372) (size : hash.length = 20)
    (view : Core.ScriptRange s.mem cursor (0x10000 + 25) (op :: tail))
    (low : 0x10000 ≤ cursor.toNat)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, tail)) :
    Returns permissions s (fun u =>
      u.pc = coreRV64EvalScriptBase + 400 ∧ u.regs 10 = 1 ∧
      readLE u.mem (child sp + 204) 4 = word op.toNat ∧
      Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
      Active hash items array position count (cursor + 1) u ctx) := by
  obtain ⟨r, dst, obj, caller, regs⟩ := state.caller
  obtain ⟨finish, header⟩ := state.vector
  obtain ⟨call, run, args⟩ := state.call pc size
  have endAt : cursor.toNat + (op :: tail).length ≤ 0x10000 + 25 := by
    have bound := view.span.symm
    change cursor.toNat + _ = 0x10000 + 25 at bound
    exact bound.le
  have room : Core.Output.payload (op :: tail) = [] := by
    rw [Core.Output.payload, Scan.read, parse]
  have gap : DisjointRead (child sp) 1744 cursor (op :: tail).length :=
    away (by
      have h : (child sp).toNat = 0x7660 := by decide
      omega)
  have frame : Span (protect ctx.reserved items array 4) (child sp) 1744 :=
    protectSpan (ctx.span (by decide))
  obtain ⟨before, u, path, ret, step, site, restored, same, vec, result⟩ :=
    Eval.Payload.readAgain (p := permissions) args regs.1.1 regs.2.2.2.2
      (readable (by decide)) (writable (by decide) (by decide)) (by decide) (by decide)
      (state.image.reader size ⟨low, endAt⟩) view state.current gap (away (by decide))
      (readable (by omega)) frame (protectSpan (ctx.span (by decide)))
      (protectSpan (ctx.span (by omega))) (protectSpan (ctx.span (by decide)))
      state.store.reader header (by rw [room]; decide)
  have keep := Eval.Payload.reusedFields state.store.reader same
  rw [room] at vec
  have len : (Script.Token.mk op []).byteSize = 1 := by
    have consumed := (Script.Token.read_consumes parse).2.2.2
    simp only [List.length_cons] at consumed
    omega
  rw [Core.ReadResult, Scan.read, parse] at result
  obtain ⟨ok, code, advance⟩ := result
  rw [len] at advance
  have pass := run.trans (path.tail step)
  have empty : Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) := by
    simpa only [List.length_nil, show reader 20 + word 0 = reader 20 from rfl,
      show word 20 = 20 from rfl] using vec.1
  have after := regs.afterRead args restored
  obtain ⟨_, _, _, _, _, _, _, _, _, s5, _⟩ := restored
  have ver := s5.trans ((args.2.2.2.2.2.2.2 21 (by decide) (by decide)).trans state.baseVersion)
  exact ⟨before, u, run.trans path, ret, step, site, ok, code, empty,
    state.image.trace pass, state.control.read frame keep, ver,
    ⟨r, dst, obj, ctx.read caller (fun _ h => .inl (.inl h)) keep, after⟩,
    advance, ⟨_, empty⟩, state.stackAfterRead keep⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
