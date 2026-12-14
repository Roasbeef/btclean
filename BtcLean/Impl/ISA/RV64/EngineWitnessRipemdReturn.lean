import BtcLean.Impl.ISA.RV64.EngineWitnessDigestLinks
import BtcLean.Impl.ISA.RV64.ExecuteRipemdReturn

/-!
  # The RIPEMD-160 bytes returned to the linked RV64 Hash160 caller

  Checked claims:
  * The wrapper returns to the original Hash160 +222 link.
  * Its return area now contains all twenty digest bytes.
  * Both stack operands and the saved caller words remain intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b : State}

/-- The Hash160 caller has resumed with the wrapper's exact twenty-byte
result and all the data for its own return to opcodeHash160. -/
structure AfterRipemd (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (out a : State) : Prop where
  /-- The actual wrapper executes through its final return. -/
  path : Returns permissions out (· = a)
  /-- Execution resumes at the original Hash160 call site. -/
  pc : a.pc = btcdRV64Hash160Base + 222
  /-- The caller stack is restored. -/
  top : a.regs 2 = hashBase old + 16
  /-- The goroutine pointer still addresses the guard. -/
  thread : a.regs 27 = 0x6000
  /-- The stack now holds the RIPEMD-160 output on the selected key. -/
  digest : ∀ j (hj : j < (Ripemd160.ripemd160 (Sha256.sha256 key.data)).length),
    a.mem (a.regs 2 + 8 + word j) = (Ripemd160.ripemd160 (Sha256.sha256 key.data))[j].toBitVec
  /-- Hash160 still has its own saved return link. -/
  saved : readLE a.mem (hashBase old + 16) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The opcode handler's allocation pointer survives. -/
  result : readLE a.mem (hashBase old + 240) 8 = window 4
  /-- The handler and dispatcher retain their links and saved engine. -/
  links : HashLinks a.mem
  /-- Both original stack operands and the caller's text remain live. -/
  data : HashLive m a.mem sig signature key
  /-- Only the output copy can change caller memory. -/
  frame : Framed out.mem a.mem (hashBase old + 16 + 8) 20

/-- The linked Ripemd160 return supplies the actual caller with all
twenty digest bytes after any admitted Sum response. -/
theorem AfterSum.leave (sum : AfterSum m sig signature key u s out)
    (ready : SumAt m sig signature key u v s) (links : HashLinks out.mem) :
    ∃ a, AfterRipemd m sig signature key out a := by
  have code := sum.held.code.wrapper
  obtain ⟨before, post, run, ret, jump, pc, stack, g, frame, bytes⟩ :=
    returnRipemd (s := out) code.1 code.2.1
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (readable (by decide)) (writable (by decide) (by decide))
      sum.pc sum.top sum.held.saved (by decide) ⟨by decide, readable (by decide)⟩
  refine ⟨post, ⟨before, post, run, ret, jump, rfl⟩, pc, stack, g.trans sum.thread,
    ?_, ?_, ?_, links.below frame (by decide),
    sum.held.data.afterStack (by decide) (by decide) frame, frame⟩
  · intro j hj
    have digest := sum.digest j hj
    rw [ready.1.dest] at digest
    rw [stack]
    exact (bytes j (hj.trans_le (Ripemd160.ripemd160_length _).le)).trans digest
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans sum.held.outer
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans sum.held.result

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
