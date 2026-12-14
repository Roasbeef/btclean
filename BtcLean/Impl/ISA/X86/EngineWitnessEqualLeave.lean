import BtcLean.Impl.ISA.X86.EngineWitnessEqualCaller

/-!
  # Checked returns from x86-64 EQUALVERIFY to Step

  Checked claims:
  * The dispatch and executeOpcode returns use the two charged
    call sites' original stack slots.
  * Step sees the exact interface words and the same memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The checked return to Step before testing the error interface. -/
structure EqualReturns (y result : State) : Prop where
  /-- The dispatcher and opcode helper both execute RET. -/
  path : ∃ mid, Returns permissions y (· = mid) ∧ mid.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧
    Returns permissions mid (· = result)
  /-- The Step error check is next. -/
  pc : result.pc = btcdAMD64EngineStepBase + 331
  /-- Step regains its stack pointer. -/
  top : result.regs 4 = child old + 128
  /-- Step regains its base pointer. -/
  base : result.regs 5 = child old + 368
  /-- The thread and TLS are unchanged. -/
  thread : result.regs 14 = 0x6000 ∧ result.fsBase = 0
  /-- The register ABI's zero vector remains clear. -/
  zero : result.regs 46 = 0 ∧ result.regs 47 = 0
  /-- The dispatcher and opcode helper forward both error words. -/
  pair : result.regs 0 = y.regs 0 ∧ result.regs 3 = y.regs 3
  /-- The two returns do not write memory. -/
  memory : result.mem = y.mem
  /-- The three enclosing callers retain their return words. -/
  saved : SavedCalls result.mem (child old) (window 0) 0x7318 0x5000

/-- Returning to the dispatcher's actual continuation takes either
interface through the two epilogues without changing its words. -/
theorem VerifiedEqual.leave (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u)
    (call : EqualCall m sig h signature key z s) (code : DispatchImages permissions live old m) :
    ∃ result, EqualReturns y result := by
  have dispatch := code.dispatch.after done.kept
  have execute := code.execute.after done.kept
  obtain ⟨first, link, second, dest, saved, tls⟩ := done.links test call
  obtain ⟨pc, top, _, thread, _, lo, hi, _⟩ := done.result.returned
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨a, mid, path, op, jump, addr, rsp, _, g, fs, l, r, mem, tag, obj⟩ :=
    leaveEqualDispatch (r := y.regs) (f := y.flags) (fs := y.fsBase)
      dispatch.1 dispatch.2.1 read top first link
  rw [← pc] at path
  obtain ⟨b, result, via, step, ret, here, stack, bp, tg, seg, low, high, heap, tab, ptr⟩ :=
    leaveOpcode (m := mid.mem) (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (by rw [mem]; exact execute.1) execute.2.1 read rsp
      (by rw [mem]; exact second) (by rw [mem]; exact dest)
  rw [← addr] at via
  refine ⟨result, ⟨mid, ⟨a, mid, path, op, jump, rfl⟩, addr, b, result, via, step, ret, rfl⟩,
    here, stack, bp, ⟨tg.trans (g.trans thread), seg.trans (fs.trans tls)⟩,
    ⟨low.trans (l.trans lo), high.trans (r.trans hi)⟩, ⟨tab.trans tag, ptr.trans obj⟩,
    heap.trans mem, ?_⟩
  rw [heap, mem]
  exact saved

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
