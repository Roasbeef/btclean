import BtcLean.Impl.ISA.X86.VerifyUnlockFindAgain

/-!
  # Checked fragments of the deletion scan

  The comparison, reader and cursor loops contain only checked steps.
  Each retained interval also includes the resolved zero-count
  memmove. The interval bounds keep that transition tied to both
  the original script and the actual temporary storage.

  Checked claims:
  * Each token start supplies the exact encoded width.
  * A checked read and copy preserve both scripts and the live frame.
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

/-- The scan alternates checked traces and the linked copies with
the explicit empty shift response at the original +209 return site. -/
abbrev FindSteps := Relation.ReflTransGen (fun s t =>
  CheckedTrace permissions s t ∨
    ∃ i h n, i + n ≤ 25 ∧ h + n ≤ 25 ∧ FindCopied (lockAt i) h n s t)

/-- Every token at a live cursor has width one, except the direct
push of the 20-byte hash which occupies 21 bytes. -/
theorem lockAt_token (size : hash.length = 20) (live : i ∈ [0, 1, 2, 23, 24])
    (width : n = if i = 2 then 21 else 1) :
    ∃ token rest, Scan.read ((Script.payToPubKeyHashScript hash).drop i) =
      some (token, rest) ∧ token.byteSize = n := by
  subst n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl
  · rw [Spend.keyHashEncoding size]
    exact ⟨_, _, Script.Interpreter.Token.read_of_lt (by decide) _, rfl⟩
  · rw [Spend.keyHashEncoding size]
    exact ⟨_, _, Script.Interpreter.Token.read_of_lt (by decide) _, rfl⟩
  · rw [Spend.keyHashEncoding size]
    have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size, show UInt8.ofNat 20 = 20 from rfl] at read
    refine ⟨_, _, read, ?_⟩
    change 1 + 0 + hash.length = 21
    rw [size]
  · rw [Spend.keyHashTail size]
    exact ⟨_, _, Script.Interpreter.Token.read_of_lt (by decide) _, rfl⟩
  rw [show 24 = 23 + 1 from rfl, ← List.drop_drop, Spend.keyHashTail size]
  exact ⟨_, _, Script.Interpreter.Token.read_of_lt (by decide) _, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked reader result and the next copy iteration append the
whole token at i while preserving both scripts and the caller. -/
theorem FindReady.copy (ready : FindReady hash signature buffer r i bytes deleted s)
    (size : hash.length = 20) (live : i ∈ [0, 1, 2, 23, 24])
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25)
    (room : bytes.length + n ≤ 25) :
    ∃ t, FindSteps s t ∧ FindReads s.mem t.mem ∧
      FindTest hash signature buffer r (lockAt (i + n)) (bytes ++ lockSlice hash i n)
        deleted t := by
  obtain ⟨u, read, frame, loop⟩ :=
    ready.again size (by omega) (by omega) (lockAt_token size live width)
  obtain ⟨t, cp, test⟩ := loop.interval size room input
  exact ⟨t, .tail (.single (.inl read)) (.inr ⟨i, _, n, input, room, cp⟩),
    frame.trans (cp.reads room), test⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
