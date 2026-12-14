import BtcLean.Impl.ISA.RV64.EngineWitnessShaResult
import BtcLean.Impl.ISA.RV64.ExecuteRipemdCall

/-!
  # The SHA-256 output at the linked RV64 RIPEMD-160 wrapper

  Checked claims:
  * The checked loop copies all 32 bytes through registers.
  * The resulting slice is readable and carries the exact SHA-256
    digest computed on the selected second scriptSig item.
  * The enclosing link, original input pointer and allocation survive.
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


/-- The linked call reads the digest from the SHA-256 return area and
enters the RIPEMD-160 wrapper with a distinct 32-byte slice. -/
structure RipemdCall (key : Script.Token) (u back t : State) : Prop where
  /-- Execution resumes at the actual SHA-256 return state. -/
  path : CheckedTrace permissions back t
  /-- The call enters the linked scriptcrypto.Ripemd160 wrapper. -/
  pc : t.pc = btcdRV64Ripemd160Base
  /-- The return link resumes the original Hash160 caller. -/
  link : t.regs 1 = btcdRV64Hash160Base + 222
  /-- The call keeps the Hash160 frame. -/
  stack : t.regs 2 = hashBase old + 16
  /-- The goroutine register still addresses the guard. -/
  thread : t.regs 27 = 0x6000
  /-- The input points at the new copy. -/
  ptr : t.regs 10 = t.regs 2 + 68
  /-- The slice contains 32 bytes. -/
  len : t.regs 11 = 32
  /-- The whole backing interval is used. -/
  cap : t.regs 12 = 32
  /-- Only the destination bytes were changed. -/
  effect : Framed back.mem t.mem (hashBase old + 84) 32
  /-- The next wrapper can read the whole digest. -/
  access : Span permissions.readable (t.regs 10) 32
  /-- Each byte is the SHA-256 result on the selected key. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    t.mem (t.regs 10 + word j) = (Sha256.sha256 key.data)[j].toBitVec
  /-- The enclosing link to opcodeHash160 survives. -/
  outer : readLE t.mem (t.regs 2) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The original input pointer remains saved. -/
  spill : readLE t.mem (hashBase old + 168) 8 = u.regs 10
  /-- The original allocation remains saved. -/
  result : readLE t.mem (hashBase old + 240) 8 = window 4

/-- From every permitted SHA-256 return the linked copy and call pass
the resulting digest to scriptcrypto.Ripemd160. -/
theorem AfterSha.invoke (after : AfterSha m sig signature key u back) :
    ∃ t, RipemdCall key u back t := by
  obtain ⟨answer, data, spill, result, _⟩ := after
  have image := data.caller
  obtain ⟨t, path, pc, link, stack, g, ptr, len, cap, effect, copy⟩ :=
    invokeRipemd (r := back.regs) image.1 image.2.1
      (by rw [answer.stack]; exact outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (by rw [answer.stack]; exact readable (by decide))
      (by rw [answer.stack]; exact writable (by decide) (by decide))
  rw [← answer.pc] at path
  rw [answer.stack] at effect
  refine ⟨t, path, pc, link, stack.trans answer.stack, g.trans answer.thread, ?_, len, cap,
    effect, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack, ptr]
  · rw [ptr, answer.stack]
    exact readable (by decide)
  · intro j hj
    rw [ptr]
    exact (copy j (hj.trans_le (Sha256.sha256_length key.data).le)).trans (answer.digest j hj)
  · rw [stack]
    apply Eq.trans _ answer.outer
    apply effect
    rw [answer.stack]
    exact separate (by decide) (by decide) (by decide)
  · exact (effect _ _ (separate (by decide) (by decide) (by decide))).trans spill
  · exact (effect _ _ (separate (by decide) (by decide) (by decide))).trans result

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
