import BtcLean.Impl.ISA.X86.EvalDeletionConsume
import BtcLean.Impl.ISA.X86.VerifyUnlockFindFirst
import BtcLean.Impl.ISA.Spend.KeyHashDeletion

/-!
  # Remaining bytes in the concrete locking script

  Only the pattern and the remaining input determine which length
  check the helper takes. Both paths preserve the same reader inputs.

  Checked claims:
  * The logical cursor selects the original script byte at that index.
  * The live registers expose equal signed and unsigned remainders.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- The reader's live registers across the pattern test. -/
structure FindSlots (i deleted : Nat) (s : State) : Prop where
  /-- The stack still points to the local comparison spill. -/
  stack : s.regs 4 = findSP
  /-- RBX points to the next candidate opcode. -/
  cursor : s.regs 3 = lockAt i
  /-- RBP holds the exact number of bytes left. -/
  remaining : s.regs 5 = word (25 - i)
  /-- R12 contains the same length after sign extension. -/
  signed : s.regs 12 = word (25 - i)
  /-- R13 counts the matches already removed. -/
  removed : s.regs 13 = word deleted
  /-- R14 addresses the pattern object. -/
  pattern : s.regs 14 = pushObject
  /-- R15 is the original end of the locking script. -/
  stop : s.regs 15 = scriptCode + 25

/-- The advancing comparison preserves all seven reader registers. -/
theorem FindSlots.keep (slots : FindSlots i deleted s)
    (kept : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 11 → t.regs j = s.regs j) :
    FindSlots i deleted t := by
  obtain ⟨a, b, c, d, e, f, g⟩ := slots
  constructor <;> simp (disch := decide) only [kept] <;> assumption

/-- Subtracting the current cursor from the original end measures
the remaining range, including zero on exhaustion. -/
theorem lockAt_remaining (limit : i ≤ 25) :
    scriptCode + 25 - lockAt i = word (25 - i) := by
  have same := lockAt_add i (25 - i)
  rw [Nat.add_sub_of_le limit] at same
  change lockAt 25 - lockAt i = _
  rw [same, BitVec.add_comm, BitVec.add_sub_cancel]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
