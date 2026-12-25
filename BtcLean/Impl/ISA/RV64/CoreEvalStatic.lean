import BtcLean.Impl.ISA.Core.ByteVector
import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.RV64.CoreEvalWord
import BtcLean.Script.Interpreter.Operations

/-!
  # The static answers of EvalScript on RV64

  Core keeps the vectors `vchFalse` and `vchTrue` in static storage. The
  first call of EvalScript builds them. The proofs start after that.

  Checked claims:
  * The vectors keep their values while the interpreter runs.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script.Interpreter (encodeBool)

/-- The static vector for an answer. -/
def answerAt (bit : Bool) : Word := if bit then coreRV64TrueVector else coreRV64FalseVector

/-- The length of the answer. -/
def answerSize (bit : Bool) : Nat := if bit then 1 else 0

/-- Both vectors are aligned. -/
theorem answer_even (bit : Bool) : (answerAt bit).toNat % 8 = 0 := by
  cases bit <;> decide

/-- A vector outside the storage and the stack of the call. Its header is
at `a` and its block at `ptr`. -/
structure StaticVector (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (a ptr : Word) (bytes : List UInt8) : Prop where
  /-- The vector. -/
  vector : ByteVector base a ptr bytes.length bytes
  /-- The header can be read. -/
  read : Span p.readable a 24
  /-- The header is in use. -/
  owned : H.Owned base a 24
  /-- The header is not on the stack. -/
  away : Apart S (a, 24)
  /-- The contents can be read. -/
  readBytes : Span p.readable ptr bytes.length
  /-- The contents are in use. -/
  ownedBytes : H.Owned base ptr bytes.length
  /-- The contents are not on the stack. -/
  awayBytes : Apart S (ptr, bytes.length)

/-- Both answers have been built. -/
def Answers (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) : Prop :=
  ∀ bit, ∃ ptr, StaticVector p H S base (answerAt bit) ptr (encodeBool bit)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {a ptr : Word} {bytes : List UInt8} {mine : List (Word × Nat)} {k : Nat}

/-- The length of an answer. -/
theorem answer_length (bit : Bool) : (encodeBool bit).length = answerSize bit := by
  cases bit <;> rfl

/-- The vector has its value at every later point. -/
theorem StaticVector.now (h : StaticVector p H S base a ptr bytes)
    (work : HeapWork H S base m mine k) : ByteVector m a ptr bytes.length bytes :=
  h.vector.keeps work.keeps h.owned (fun b mem => by
      rw [scriptBlocks] at mem
      split at mem
      · cases mem
      · rw [List.mem_singleton.mp mem]
        exact h.ownedBytes)
    (List.forall_mem_singleton.mpr h.away) (List.forall_mem_singleton.mpr fun b mem => by
      rw [scriptBlocks] at mem
      split at mem
      · cases mem
      · rw [List.mem_singleton.mp mem]
        exact h.awayBytes)

/-- A later point can serve as the new start. -/
theorem StaticVector.later {T : Word × Nat} (h : StaticVector p H S base a ptr bytes)
    (work : HeapWork H S base m mine k) (part : Part T S) :
    StaticVector p H T m a ptr bytes :=
  ⟨h.now work, h.read, fun i lt => work.old (h.owned i lt), h.away.mono part, h.readBytes,
    fun i lt => work.old (h.ownedBytes i lt), h.awayBytes.mono part⟩

end BtcLean.Impl.ISA.RV64.CoreEval
