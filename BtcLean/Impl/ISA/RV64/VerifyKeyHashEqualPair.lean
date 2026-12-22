import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualImage
import BtcLean.Impl.ISA.RV64.EvalEqualSelect

/-!
  # The two RV64 key hash comparison operands

  The stack invariant supplies both occupied headers and their
  independent backing arrays after the reader and dispatcher finish.

  Checked claims:
  * Equality selects the digest and commitment in the four-slot vector.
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
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- The last insertion reused the exact four-slot allocation from
the duplicate stage. -/
theorem PushedCommitment.array_eq
    (run : PushedCommitment hash signature key ptr address array fresh out z) :
    array = headers 4 := by
  obtain ⟨_, read, _⟩ := run.1
  obtain ⟨_, _, _, _, supply, _⟩ := read.1
  exact supply.1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At equality entry both 20-byte vector headers describe the
live bytes of the digest and the selected locking commitment. -/
theorem Active.pair {ctx : LoopFrame} {position count : Nat} {cursor : Word}
    (state : Active hash (hashItems ptr address signature key hash)
      array position count cursor s ctx) (size : hash.length = 20) :
    Core.Output.Holds s.mem (array + 48) (payload 2) (payload 2 + 20) (Hash160.hash160 key) ∧
    Core.Output.Holds s.mem (array + 72) (payload 3) (payload 3 + 20) hash := by
  have contents := state.store.contents.1
  have digest : Core.Output.Holds s.mem (array + 48) (payload 2)
      (payload 2 + word (Hash160.hash160 key).length) (Hash160.hash160 key) :=
    contents 2 (by simp [hashItems])
  have literal : Core.Output.Holds s.mem (array + 72) (payload 3)
      (payload 3 + word hash.length) hash := contents 3 (by simp [hashItems])
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  exact ⟨digest, literal⟩

/-- The equality handler receives the caller's actual vector and
locates its two upper slots without changing the operand bytes. -/
theorem Entered.select {ctx : LoopFrame}
    (entry : Entered hash (hashItems ptr address signature key hash)
      array 3 3 (0x10000 + 24) 136 1994 s ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64EvalScriptBase + 6162 ∧ t.regs 25 = array ∧ t.regs 26 = array + 96 ∧
      t.regs 15 = 96 ∧ t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
      LoopRegs s.regs t.regs ∧ t.mem = s.mem) := by
  obtain ⟨pc, _, _, _, _, state⟩ := entry
  obtain ⟨_, dst, _, regs⟩ := state.regs
  have head := regs.1.2.2.2.1.trans dst
  obtain ⟨image, ex⟩ := state.image.interpreter size
  have selected := Eval.Equal.select (r := s.regs) (array := array) image ex
    (by rw [head]; exact readable (by decide)) (by rw [head]; decide)
    (by rw [head]; exact state.store.header.1) (by rw [head]; exact state.store.header.2.1)
    (state.image.factor size) (access (by decide))
  rw [← pc] at selected
  exact selected

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
