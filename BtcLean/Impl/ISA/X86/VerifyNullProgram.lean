import BtcLean.Impl.ISA.X86.VerifyNullWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockSigBound

/-!
  # The null-signature caller and the locking script

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The original locking bytes are still mapped at the helper entry.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The external program bytes at the helper still encode the same
25-byte locking script presented to the interpreter. -/
theorem NullSource.program (src : NullSource hash m) (size : hash.length = 20) :
    Core.ScriptRange m data (data + 25) (Script.payToPubKeyHashScript hash) := by
  obtain ⟨_, _, _, _, lock, keep⟩ := src
  rw [Spend.keyHashEncoding size]
  have view := lock.program.view
  simp only [List.length_cons, List.length_append, size, List.length_nil] at view
  apply view.after
  intro i hi
  have src : External data 25 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have fit : i + 1 ≤ 25 := by simpa [size] using hi
  have eq := keep _ _ ⟨src.1.field i 1 fit, src.2.field i 1 fit⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
