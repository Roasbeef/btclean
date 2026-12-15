import BtcLean.Impl.ISA.RV64.ExecutePatternMove
import BtcLean.Impl.ISA.RV64.EngineWitnessPatternStore

/-!
  # The allocation reply rejoins the signature encoder

  Checked claims:
  * Each actual allocation reply reaches the sufficient-capacity
    branch with the original saved source and the new header.
  * The writes leave all immutable input and code bytes unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- Control rejoins the caller on the branch that needs no growth. -/
structure PatternFilled (j : State) (bytes : List UInt8) (s t : State) : Prop where
  /-- Every instruction after the external return is checked. -/
  trace : CheckedTrace permissions s t
  /-- The encoder is ready to save the result for memmove. -/
  pc : t.pc = btcdRV64PushEncodingBase + 284
  /-- The stack pointer and goroutine are unchanged. -/
  caller : t.regs 2 = patternSP ∧ t.regs 27 = 0x6000
  /-- The three size registers agree with the independent encoding. -/
  args : t.regs 5 = word (signatureHeader bytes).length ∧
    t.regs 6 = word (Script.pushEncoding bytes).length ∧ t.regs 10 = patternPtr ∧
    t.regs 11 = word (Script.pushEncoding bytes).length ∧ t.regs 13 = word bytes.length
  /-- Exactly the selected header stores occurred. -/
  mem : t.mem = patternHeader s.mem bytes.length
  /-- The original signature pointer is available for the copy. -/
  ptr : readLE t.mem (patternSP + 96) 8 = j.regs 13
  /-- The original pushed signature fits the element limit. -/
  limit : bytes.length ≤ 520

/-- Every store remains within the first three pattern bytes. -/
theorem patternHeader_bound (limit : bytes.length ≤ 520) :
    Framed m (patternHeader m bytes.length) patternPtr 3 := by
  have small : (signatureHeader bytes).length ≤ 3 := by
    rw [signatureHeader_length limit]
    split_ifs <;> decide
  exact fun _ _ gap => patternHeader_frame limit _ _ (fun i hi => small.trans (gap i hi))

/-- Explicit stack or heap writes outside the static image cannot
affect code or the original script arguments. -/
theorem patternPreserves (frame : Framed m heap patternPtr n)
    (high : patternPtr.toNat + n ≤ 0x4070000) :
    Core.Heap.Preserved live old 296 m heap := by
  have block : Storage live permissions.readable patternPtr n :=
    ⟨by decide, readable high, interval (high.trans (by decide)) (fun _ lo _ alive =>
      Nat.not_lt_of_le ((show 0x4000000 ≤ patternPtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held _ => frame _ _ (block.apart held).flip

/-- A fresh allocation resumes at the selected store sequence and
retains the actual signature pointer from the incoming caller. -/
theorem PatternAllocation.fill (alloc : PatternAllocation scratch signature.data s u)
    (call : RemovalCall m h signature t x j) (start : PatternCall j k)
    (ask : PatternRequest signature.data k s) :
    ∃ v, PatternFilled j signature.data u v := by
  obtain ⟨_, cap, ptr, len, _, _, _⟩ := ask.saved start call
  have keep := alloc.caller.2.2.2
  have first := (call.code 2 rfl).after (start.kept.trans (ask.kept.trans alloc.kept))
  have limit := call.input.2.2.2.2
  obtain ⟨v, path, pc, stack, g, width, size, result, count, payload, mem⟩ :=
    fillPattern (q := u.regs) (bytes := signature.data) first.1 first.2.1
      (alloc.caller.2.1.trans ask.call.stack) alloc.ptr
      ((keep.read (bufferCaller (by decide) (by decide) (by decide))).trans cap)
      ((keep.read (bufferCaller (by decide) (by decide) (by decide))).trans len) limit
  rw [← ask.call.link, ← alloc.caller.1] at path
  refine ⟨v, path, pc, ⟨stack, g.trans (alloc.caller.2.2.1.trans ask.call.thread)⟩,
    ⟨width, size, result, count, payload⟩, mem, ?_, limit⟩
  rw [mem]
  exact (patternHeader_bound limit _ _ (separate (by decide) (by decide) (by decide))).trans
    ((keep.read (bufferCaller (by decide) (by decide) (by decide))).trans ptr)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
