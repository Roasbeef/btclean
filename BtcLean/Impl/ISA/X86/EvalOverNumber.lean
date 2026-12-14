import BtcLean.Impl.ISA.X86.EvalOverFailure
import BtcLean.Impl.ISA.X86.EvalNumberStart

/-!
  # Positive numbers and 202 OP_NOPs in the x86-64 interpreter

  The initial number allocates a one-byte encoding and one stack
  element. The count error leaves both allocations intact.

  Checked claims:
  * The interpreter returns false with its one encoded number
    still available to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}
  {holds : Memory → Prop} {s t : State}

namespace Numeric

/-- For a positive small integer followed by 202 OP_NOPs the linked
interpreter returns false with the operation count error. It leaves
the one-byte payload and its stack element for the caller. -/
theorem returns_numberOverLimit
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate 202 97))
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low fs err canary n)
    (inputs : Copy.NopInputs p live m r base low sp err data (op :: List.replicate 202 97).length)
    (runtime : Allocations p live response base low ⟨base, r, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧ Number.Allocation live p buf ∧
      StackMove.Allocation (owned live buf) p fresh ∧
      CountFailure (fun heap => Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n))
        live r m low sp fs err ret fresh after := by
  obtain ⟨s, buf, fresh, via, byte, alloc, site⟩ :=
    startNumber (f := f) prog (by simp) pos bound opcode env inputs runtime
  have intact {heap : Memory}
      (item : Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n)) :
      Output.Holds (countError heap err) fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
    refine ⟨item.1.after ?_, ?_⟩
    · intro i hi
      exact countError_read (fun nz =>
        (alloc.apart ((env.reserved.status nz).1.mono (fun _ h => .inl h))).flip.field i 8 hi)
    intro i hi
    have length : (Script.ScriptNum.encode n).length = 1 := by
      rw [RV64.Eval.Numeric.encode_positive pos bound]
      rfl
    have eq : readLE (countError heap err) buf 1 = readLE heap buf 1 :=
      countError_read (fun nz => (byte.apart (env.reserved.status nz).1).flip)
    rw [readByte, readByte] at eq
    have value : countError heap err buf = heap buf := by
      simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
    have zero : i = 0 := by omega
    subst i
    simpa [word, value] using item.2 0 hi
  obtain ⟨before, after, path, dec, step, done⟩ :=
    site.returns_overLimit prog env.reserved (env.loopAccess pos bound byte alloc) inputs intact
  exact ⟨before, after, buf, fresh, via.append path, dec, step, byte, alloc, done⟩

end Numeric

end BtcLean.Impl.ISA.X86.Eval
