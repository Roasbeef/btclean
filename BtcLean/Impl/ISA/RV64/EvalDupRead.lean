import BtcLean.Impl.ISA.RV64.EvalDupStep

/-!
  # The RV64 opcode read after OP_DUP

  The first opcode has grown the main vector. The old vector header
  no longer describes the current heap. The reader uses the updated
  heap and the original, protected script object.

  Checked claims:
  * The next iteration reads OP_HASH160 at the advanced cursor.
  * The reader preserves the exit frame, signature inputs, mask and all ranges
    outside its writes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Inherited Images)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias base fn sp data stop guard canary array : Word} {r : Nat → Word}
  {s t u : State} {m heap out saved : Memory} {tail : List UInt8}
  {items : StackItems.Items} {count : Nat}

/-- The live script object, suffix and reader fields suffice to
read OP_HASH160 from the second byte and return to dispatch with
one operation charged and the same signature arguments. -/
theorem readHash
    (ctx : Context p live m r bias fn sp guard canary data stop (118 :: 169 :: tail))
    (obj : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (away : DisjointRead (r 10) 24 (r 11) 32)
    (loop : Waiting (bias + coreRV64EvalScriptBase) sp (data + 1) stop 1 1 r s)
    (exit : ExitFrame p saved s.mem (bias + coreRV64EvalScriptBase) sp guard canary r)
    (keep : Payload.CopiedReads live r sp m s.mem)
    (images : Images p live m s.mem) (mask : readLE s.mem (sp + 64) 8 = enabledMask)
    (carry : Bool := false) :
    let base := bias + coreRV64EvalScriptBase
    CheckedArrives p s (fun t =>
      DecodedAt base sp (data + 1) stop 1 1 169 r t ∧ (slots sp).Preserved 112 s.mem t.mem ∧
      WithInputs carry (readLE t.mem (sp + 64) 8 = enabledMask)
        (t.regs 21 = s.regs 21 ∧ SigKept sp s.mem t.mem) ∧
      ExitFrame p saved t.mem base sp guard canary r) := by
  have prog := ctx.prog
  have rd := prog.reader
  have same := keep.field obj low prog.object away
  have ptr : readLE s.mem (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using same 0 8 (by decide)
  have storage : Storage s.mem (r 11) data (118 :: 169 :: tail).length := by
    unfold Storage
    erw [ptr, same 28 4 (by decide)]
    exact prog.storage
  have src : Payload.Sequence.Source p live sp stop r m data (118 :: 169 :: tail) :=
    ⟨prog.view, ctx.env.script, ctx.readable, rd.script.1, prog.script, ctx.away⟩
  have bytes := src.after keep
  have fits : 1 + (169 :: tail).length ≤ (118 :: 169 :: tail).length := by simp [Nat.add_comm]
  have here : Reader p s.mem (bias + coreRV64EvalScriptBase) sp guard (data + 1)
      (169 :: tail).length :=
    ⟨images rd.code rd.exec ctx.env.reader, rd.exec, rd.safe,
      clearSlots (src.low.field _ _ fits) (src.safe.1.field _ _ fits),
      ⟨by omega, src.read.field 1 1 (by simp)⟩, rd.read, rd.write,
      ⟨exit.check.1, exit.check.2.1, rd.cell.2.2⟩, rd.key⟩
  obtain ⟨t, path, state, outside, ⟨kept, inputs⟩, frame⟩ :=
    readTokenFrame loop exit prog.write prog.size prog.ptr here (storage.endAt bytes)
      (bytes.drop (k := 1) (by simp)) (by decide) true
  exact ⟨t, path, state, outside, WithInputs.intro (kept.trans mask) inputs, frame⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
