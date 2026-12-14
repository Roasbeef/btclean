import BtcLean.Impl.ISA.X86.VerifySplitContext

/-!
  # The linked reader and copy helper at the locking entry

  Carry the caller's image mappings and thread guard through the
  first interpreter call. These inputs leave the vector contents
  unconstrained. The occupied vector is supplied separately by
  SplitCall at the same reached state.

  Checked claims:
  * The second interpreter can read the entire locking script.
  * The helper images and stack frame are ready for an insertion.
  * The destination misses both execution outputs.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

variable {payload : List UInt8}

/-- The occupied stack is outside the locking interpreter's frame
and execution record, including the optional status output. -/
theorem SplitCall.outside
    (h : SplitCall p live base sp low fs canary r m fresh ptr payload u)
    (slot : Status p sp (r 9)) :
    Eval.Outside (r 9) (u.regs 9) (u.regs 7) 24 := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, output, _⟩ := h.call
  rw [dst, output]
  refine ⟨?_, ?_, fun nz => (slot nz).2.field 1984 24 (by decide)⟩
  all_goals
    rw [BitVec.add_assoc]
    apply DisjointRead.atOffsets
    decide

/-- The caller's copy frame, allocator, linked reader and sized
delete remain available for the second script. -/
theorem LockFrame.inputs
    (h : LockFrame p live low sp (r 9) m u.mem)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 u)
    (ctx : Context p m bias sp fs (r 9) canary)
    (res : Zero p live remaining m bias sp low fs canary r)
    (pk : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size) :
    Eval.Payload.Inputs p live u.mem u.regs (bias + coreAMD64EvalScriptBase) sp low
      fs (r 9) canary data bytes.length := by
  have dst := call.2.2.2.2.2.1
  have c := res.copy
  have key := c.key
  have value := h.1 _ _ ⟨key.1, key.2.2.2.1, ctx.away⟩
  refine ⟨?_, ?_, ⟨span, gap, ?_⟩, read, reader, ?_⟩
  · rw [dst]
    exact liveExit res.image res.frame ctx.status (fun nz => (res.status nz).mono res.subset)
  · rw [dst]
    exact { c with
      code := { c.code with mapped := h.2 c.code.mapped c.exec c.code.span }
      alloc := { c.alloc with mapped := h.2 c.alloc.mapped c.entry c.alloc.span }
      key := ⟨key.1, key.2.1, value.trans key.2.2.1, key.2.2.2⟩ }
  · rw [dst]
    exact pk.script.1.storeField 1984 24 (by decide)
  rw [pushDelete]
  have held := res.release.2.2.mono res.subset
  exact ⟨held, h.2 res.release.1 res.release.2.1 held, res.release.2.1⟩

/-- The single unlocking push retains the locking interpreter's
script access, insertion helper and release resources. -/
theorem SplitPath.inputs
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u)
    (ctx : Context p m bias sp fs (r 9) canary)
    (res : Zero p live remaining m bias sp low fs canary r)
    (pk : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size) :
    Eval.Payload.Inputs p live u.mem u.regs (bias + coreAMD64EvalScriptBase) sp low
      fs (r 9) canary data bytes.length :=
  (h.frame res.copy.write).inputs h.passed.call ctx res pk span gap read reader

end BtcLean.Impl.ISA.X86.Verify
