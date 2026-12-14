import BtcLean.Impl.ISA.X86.VerifyUnlockLock
import BtcLean.Impl.ISA.X86.VerifyDupEntry

/-!
  # The first OP_DUP of a locking script on x86-64

  The locking interpreter resets its local counters and reader while
  keeping the occupied main stack. Its first opcode can be followed by
  arbitrary bytes up to the script length limit.

  Checked claims:
  * The saved CHECKSIG inputs can travel with the locking stack.
  * The original payloads and locking bytes survive the first read.
  * Dispatch reaches +6656 with exactly the remaining suffix.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {src endSig : Word} {op : UInt8} {tail program : List UInt8}
  {tokens : List Script.Token} {items : StackItems.Items} {count : Nat}

/-- A second interpreter's prelude and first read preserve the whole
inherited stack and the bytes of the locking script. -/
theorem LockStack.afterRead
    (h : LockStack p live bias sp low fs canary data stop r m bytes array count items s)
    (frame : Span live sp 2640) (scratch : Span live low 136)
    (status : Status p sp (r 9))
    (after : Eval.AfterRead s.regs s.mem t.mem sp (r 9)) :
    MainStack p live t.mem sp array count items ∧ ScriptRange t.mem data stop bytes := by
  have env := h.inputs
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, output, _⟩ := h.call
  have record : Span live (s.regs 9) 40 := by
    rw [output]
    exact frame.field 2304 40 (by decide)
  have outside : Eval.Outside (r 9) (s.regs 9) (s.regs 7) 24 := by
    rw [dst, output]
    refine ⟨?_, ?_, fun nz => (status nz).2.field 1984 24 (by decide)⟩
    all_goals
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      decide
  have above : DisjointRead sp 1848 (s.regs 7) 24 :=
    fun i hi => le_trans (by decide : 1848 ≤ 1856) (env.reserved.away.flip i hi)
  have caller : Span live sp 1848 := by simpa using frame.field 0 1848 (by decide)
  refine ⟨h.main.after (h.main.header.after ?_) ?_, h.program.view.after ?_⟩
  · intro i hi
    change s.regs 7 = sp + 1984#64 at dst
    rw [← dst]
    exact Eval.Numeric.fieldAfterRead after (Eval.Numeric.childGap env.copy.depth
      env.copy.output.2.2.2) ⟨above, outside⟩ i 8 hi
  · intro a k gap
    exact (after a k (Eval.Numeric.childGap env.copy.depth (gap _ _ scratch))
      (gap _ _ caller)).trans (Eval.pending_read _ ⟨gap _ _ (record.field 36 4 (by decide)),
        gap _ _ (record.field 33 1 (by decide)), fun nz => gap _ _ (env.reserved.status nz).1⟩)
  intro i hi
  have eq := Eval.Numeric.fieldAfterRead after
    (Eval.Numeric.childGap env.copy.depth env.script.2.1) h.program.script i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The real first read of a locking OP_DUP reaches its handler with
the next cursor, original script end and entire inherited stack. -/
theorem LockStack.dup
    (h : LockStack p live bias sp low fs canary data stop r m (118 :: tail) array count items s)
    (frame : Span live sp 2640) (scratch : Span live low 136) (status : Status p sp (r 9))
    (small : (118 :: tail).length ≤ 10000) (table : DupTable p live m bias sp low (r 9))
    (carry : Bool := false) :
    let eval := bias + coreAMD64EvalScriptBase
    let ret := bias + coreAMD64VerifyScriptBase + 523
    CheckedArrives p s (fun t =>
      Eval.Dup.AtCursor p s.mem s.regs eval sp fs (r 9) ret (data + 1) stop t ∧
      Eval.WithInputs carry (Eval.Dup.LoopData s.regs t.mem sp)
        (Eval.InputSlots t.mem sp data (s.regs 1) s.regs) ∧
      MainStack p live t.mem sp array count items ∧
      ScriptRange t.mem (data + 1) stop tail) := by
  obtain ⟨image, apart, gap, read⟩ := table.atCall h.frame.1 h.call
  have start : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    have pc := h.call.1
    rw [eval_location] at pc
    rw [← pc, ← h.call.2.1]
  have run := Eval.Dup.enterPrefix (f := s.flags) h.program small image apart
    (Eval.Numeric.childGap h.inputs.copy.depth gap) read carry
  rw [start] at run
  obtain ⟨ok, t, steps, entered, fields⟩ := run
  obtain ⟨stack, range⟩ := h.afterRead frame scratch status entered.2.2.2.2.1
  exact ⟨ok, t, steps, entered, fields, stack, range.drop (k := 1) (by simp)⟩

end BtcLean.Impl.ISA.X86.Verify
