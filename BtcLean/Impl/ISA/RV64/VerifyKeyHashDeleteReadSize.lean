import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReader
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteDecision

/-!
  # Token sizes at the six deletion cursors

  The actual reader result includes the opcode output, iterator
  and success bit. Only the last two steer this caller.

  Checked claims:
  * readSize advances by exactly one opcode or one full hash push.
  * readFinished leaves the exhausted iterator unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


open BtcLean.Script BtcLean.Script.Interpreter

/-- The successful reads move by one byte except at the 20-byte
commitment. No read starts inside its payload. -/
theorem readSize {p op value : Word} (size : hash.length = 20)
    (cursor : DeleteCursor idx) (lt : idx < 25) (width : n = if idx = 2 then 21 else 1)
    (read : Core.ReadResult (lockTail hash idx) (lockAt idx) p op value) :
    value = 1 ∧ p = lockAt (idx + n) := by
  rw [lockAt_add, width]
  rw [Core.ReadResult, lockTail] at read
  simp only [DeleteCursor, List.mem_cons, List.not_mem_nil, or_false] at cursor
  rcases cursor with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Spend.keyHashEncoding size, List.drop_zero, Scan.read,
      Token.read_of_lt (by decide)] at read
    exact ⟨read.1, read.2.2⟩
  · rw [Spend.keyHashEncoding size, List.drop_succ_cons, List.drop_zero, Scan.read,
      Token.read_of_lt (by decide)] at read
    exact ⟨read.1, read.2.2⟩
  · have parse := Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size, show UInt8.ofNat 20 = 20 by rfl] at parse
    rw [Spend.keyHashEncoding size, List.drop_succ_cons, List.drop_succ_cons,
      List.drop_zero, Scan.read, parse] at read
    refine ⟨read.1, ?_⟩
    have moved : p = lockAt 2 + word (1 + 0 + hash.length) := read.2.2
    rw [size] at moved
    exact moved
  · rw [Spend.keyHashTail size, Scan.read, Token.read_of_lt (by decide)] at read
    exact ⟨read.1, read.2.2⟩
  · rw [show 24 = 23 + 1 by rfl, ← List.drop_drop, Spend.keyHashTail size,
      List.drop_succ_cons, List.drop_zero, Scan.read, Token.read_of_lt (by decide)] at read
    exact ⟨read.1, read.2.2⟩
  omega

/-- The script is exhausted at offset 25 and the failed read leaves
its iterator precisely at the end. -/
theorem readFinished {p op value : Word} (size : hash.length = 20)
    (read : Core.ReadResult (lockTail hash 25) (lockAt 25) p op value) :
    value = 0 ∧ p = lockAt 25 := by
  have empty : lockTail hash 25 = [] :=
    List.eq_nil_of_length_eq_zero (lockTail_length size)
  rw [Core.ReadResult, empty, Scan.read] at read
  exact ⟨read.1, read.2.2.trans (BitVec.add_zero _)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
