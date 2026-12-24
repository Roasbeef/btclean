import BtcLean.Impl.ISA.X86.VerifyUnlockFindTest

/-!
  # The retained portion of the original locking program

  The input addresses are byte offsets into the original script.
  Testing at a later cursor only needs the input subrange between
  the two cursors. This includes a length byte on the hash token.

  Checked claims:
  * Each bounded input interval has the expected address and bytes.
  * The copy step appends that exact interval before the next test.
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

/-- The scriptCode cursor at the given byte offset. -/
def lockAt (i : Nat) : Word := scriptCode + word i

/-- The fragment between the saved input pointer and the advanced cursor. -/
def lockSlice (hash : List UInt8) (i n : Nat) : List UInt8 :=
  ((Script.payToPubKeyHashScript hash).drop i).take n

/-- Advancing a script cursor adds the byte count to the current one. -/
theorem lockAt_add (i n : Nat) : lockAt (i + n) = lockAt i + word n := by
  rw [lockAt, lockAt, word, BitVec.ofNat_add, BitVec.add_assoc]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every in-bounds interval contains the exact requested bytes
and has the requested length. -/
theorem FindObjects.slice (input : FindObjects hash signature buffer m)
    (size : hash.length = 20) (within : i + n ≤ 25) :
    (lockSlice hash i n).length = n ∧
      Core.ScriptRange m (lockAt i) (lockAt (i + n)) (lockSlice hash i n) := by
  have pos : i ≤ (Script.payToPubKeyHashScript hash).length := by
    rw [Spend.keyHashLength size]
    omega
  have len : (lockSlice hash i n).length = n := by
    rw [lockSlice, List.length_take, List.length_drop, Spend.keyHashLength size]
    omega
  refine ⟨len, ?_, by omega, ?_⟩
  · rw [lockAt, lockAt, len]
    simp only [BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  intro j hj
  have inside : j < ((Script.payToPubKeyHashScript hash).drop i).length := by
    rw [List.length_drop, Spend.keyHashLength size]
    omega
  exact ((input.script.drop pos).contents j inside).trans (by simp [lockSlice])

/-- The copy loop preserves both current cursors and appends the
original bytes between them, ending at the next pattern test. -/
theorem FindLoop.interval
    (loop : FindLoop hash signature buffer r (lockAt i) (lockAt (i + n)) bytes deleted s)
    (size : hash.length = 20) (room : bytes.length + n ≤ 25) (within : i + n ≤ 25) :
    ∃ t, FindCopied (lockAt i) bytes.length n s t ∧
      FindTest hash signature buffer r (lockAt (i + n))
        (bytes ++ lockSlice hash i n) deleted t := by
  obtain ⟨len, src⟩ := loop.inputs.slice size within
  obtain ⟨u, copied, point⟩ := loop.retain src size (by omega) (by omega)
  rw [len] at copied
  exact ⟨u, copied, point⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
