import BtcLean.Impl.ISA.RV64.VerifyKeyHashLive

/-!
  # The RV64 Core program after HASH160

  The pending direct push and its two trailing opcodes
  remain in the original locking script. A continuation
  starts at the exact fourth response.

  Checked claims:
  * The 23 pending bytes still encode the commitment and both checks.
  * Subsequent proofs can use the original handler and returned vector.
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

/-- A framed crypto response leaves every byte outside its
temporaries and 20-byte result unchanged. -/
theorem HashFrame.byte {heap : Memory} {p : Word} {n i : Nat} (frame : HashFrame m heap)
    (temp : DisjointRead 0x7000 3224 p n) (dst : DisjointRead (reader 20) 20 p n)
    (hi : i < n) : heap (p + word i) = m (p + word i) := by
  have fit : i + 1 ≤ n := hi
  have eq := frame _ _ (temp.field i 1 fit) (dst.field i 1 fit)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The next token after the linked HASH160 handler is still the
original 20-byte hash push followed by EQUALVERIFY and CHECKSIG. -/
theorem HandlerHistory.rest
    (run : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange out.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) := by
  obtain ⟨_, origin, _, frame, _⟩ := run
  apply origin.rest.after
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact frame.byte (away (by decide)) (away (by decide)) bound

/-- The original caller has the unchanged hash push after both hash objects. -/
theorem FromHandler.rest (run : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange out.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) :=
  run.history.rest size

/-- A continuation receives the actual post-Finalize state, its
digest vector and the original handler evidence, for each sequence
of response choices on the reached path. -/
theorem HashThrough.continueWith
    {P Q : Word → Word → Word → Word → State → State → Prop}
    (path : HashThrough sig hash signature key P)
    (step : ∀ ptr address array fresh x out,
      Hashed signature key ptr address array fresh out →
      FromHandler sig hash signature key ptr address array fresh out →
      P ptr address array fresh x out → Q ptr address array fresh x out) :
    HashThrough sig hash signature key Q := by
  obtain ⟨ptr, address, array, fresh, x, start, after⟩ := path
  refine ⟨ptr, address, array, fresh, x, start, fun first => ?_⟩
  obtain ⟨z, sha, next⟩ := after first
  refine ⟨z, sha, fun second => ?_⟩
  obtain ⟨v, w, u, ready, later⟩ := next second
  refine ⟨v, w, u, ready, fun third => ?_⟩
  obtain ⟨t, fin, last⟩ := later third
  refine ⟨t, fin, fun fourth => ?_⟩
  obtain ⟨returned, prior⟩ := last fourth
  exact ⟨returned, step _ _ _ _ _ _ returned (fin.origin fourth) prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
