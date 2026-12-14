import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdReturn
import BtcLean.Impl.ISA.RV64.ExecuteHashReturn
import BtcLean.Crypto.Hash160

/-!
  # Return to the RV64 opcode handler with the selected key hash

  Checked claims:
  * Both twenty-byte copies preserve the digest and the live slots.
  * The linked return restores the handler's stack and reaches
    opcodeHash160 +94 with Lean HASH160 in the stack return area.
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

/-- The opcode handler resumes after its hash call with both original
unlocking items and a complete twenty-byte stack return value. -/
structure AfterHash (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (a b : State) : Prop where
  /-- Hash160 returned through its actual final JALR. -/
  path : Returns permissions a (· = b)
  /-- Execution continues in the original opcode handler. -/
  pc : b.pc = btcdRV64OpcodeHash160Base + 94
  /-- The stack pointer addresses the handler's frame. -/
  top : b.regs 2 = hashBase old + 136
  /-- The original goroutine pointer survives. -/
  thread : b.regs 27 = 0x6000
  /-- The stack result equals Lean HASH160 of the second unlocking item. -/
  digest : ∀ j (hj : j < (Hash160.hash160 key.data).length),
    b.mem (b.regs 2 + 8 + word j) = (Hash160.hash160 key.data)[j].toBitVec
  /-- The saved pointer designates the allocation awaiting the result. -/
  result : readLE b.mem (hashBase old + 240) 8 = window 4
  /-- The original links and receiver survive. -/
  links : HashLinks b.mem
  /-- Both original stack items and the zeroed allocation survive. -/
  data : HashLive m b.mem sig signature key
  /-- The reached opcode handler remains mapped. -/
  image : Loaded live old b.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
    (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
  /-- The two digest transfers remain inside the opcode scratch area. -/
  frame : Framed a.mem b.mem (hashBase old) 296

/-- The two linked copies carry the selected key hash into the original
handler's return area without changing the allocation or stack items. -/
theorem AfterRipemd.leave (before : AfterRipemd m sig signature key out a)
    (image : Loaded live old m btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)) :
    ∃ b, AfterHash m sig signature key a b := by
  have code := before.data.caller
  obtain ⟨last, post, run, ret, jump, pc, stack, g, mid, first, final⟩ :=
    returnHash (s := a) code.1 code.2.1
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (readable (by decide)) (writable (by decide) (by decide))
      before.pc before.top before.saved (by decide) ⟨by decide, readable (by decide)⟩
  have temp := before.data.afterStack (by decide) (by decide) first.1
  have held := temp.afterStack (by decide) (by decide) final.1
  have saved := before.links.below first.1 (by decide)
  refine ⟨post, ⟨last, post, run, ret, jump, rfl⟩, pc, stack, g.trans before.thread,
    ?_, ?_, ?_, held, image.after held.kept, ?_⟩
  · intro j hj
    have digest := before.digest j hj
    rw [before.top] at digest
    rw [stack]
    have bound := hj.trans_le (Hash160.hash160_length _).le
    exact (final.2 j bound).trans ((first.2 j bound).trans digest)
  · have keep := (first.1 _ _ (separate (by decide) (by decide) (by decide))).trans before.result
    exact (final.1 _ _ (separate (by decide) (by decide) (by decide))).trans keep
  · apply saved.after final.1
    all_goals exact separate (by decide) (by decide) (by decide)
  intro x k gap
  exact (final.1 _ _ (gap.storeField 144 20 (by decide))).trans
    (first.1 _ _ (gap.storeField 116 20 (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
