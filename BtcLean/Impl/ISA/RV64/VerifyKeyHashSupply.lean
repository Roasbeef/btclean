import BtcLean.Impl.ISA.RV64.VerifyKeyHashCommitment

/-!
  # The RV64 payload index after stack replacement

  The allocator tracks the next unused payload slot outside
  the guest memory permissions. Follow its value from growth
  through the hash methods and both releases.

  Checked claims:
  * The next free slot has index three.
  * All three retained payloads lie below that slot.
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
open VerifySequencePool (index tag unchanged deleted moved)
open Core.SequencePool (Earlier)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The duplicate grows a two-item stack. The second allocation
uses slot two and advances the private index to three. -/
theorem HandlerHistory.index
    (origin : HandlerHistory sig hash signature key ptr address array fresh out) :
    VerifySequencePool.index out.mem = 3 := by
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, _, _, _, step, after⟩ := origin
  obtain ⟨_, _, _, _, _, calls, ⟨_, req, reply, _⟩, tail⟩ := step
  obtain ⟨_, _, _, load, ⟨_, drop, ret, _⟩, run, _, jump⟩ := calls
  obtain ⟨_, _, ⟨_, header, data⟩, copy, relocate, _⟩ := load
  obtain ⟨_, mark⟩ := VerifySequencePool.largerAddress header (by simp)
  obtain ⟨_, more⟩ := VerifySequencePool.dataAddress data (.inl rfl) mark (by simp)
  have first := (unchanged (relocate.trans drop.1)).trans
    ((VerifySequencePool.copied copy).trans more)
  have next := (unchanged ((run.tail jump).trans req.1)).trans
    ((deleted drop.2.1 ret).trans first)
  have entry := (unchanged (tail.trans after)).trans ((deleted req.2.1 reply).trans next)
  exact (congrArg BitVec.toNat (frame tag 8 (away (by decide)) (away (by decide)))).trans entry

/-- The original HASH160 entry also leaves three occupied payload slots. -/
theorem FromHandler.index
    (origin : FromHandler sig hash signature key ptr address array fresh out) :
    VerifySequencePool.index out.mem = 3 :=
  origin.history.index

/-- Reusing a payload slot does not advance the allocator's
private index. The complete path leaves the next slot free. -/
theorem Stacked.indexFrom (run : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out) :
    VerifySequencePool.index t.mem = 3 := by
  obtain ⟨_, copy, back⟩ := run.1
  obtain ⟨_, _, alloc, path, _, _, move, _⟩ := copy
  obtain ⟨_, _, _, _, gone, starts, pc, _, _, ra, _, _, arg, reply, _⟩ := alloc
  rw [reuseReply pc ra arg] at reply
  cases Option.some.inj reply
  obtain ⟨_, _, publish, target, _, _, _, _, _, _, _, _, _, reply, _, last, _⟩ := back
  obtain ⟨_, pop, del, _, _, _, _, _, _, _, _, _, free, _⟩ := gone
  have drop := (deleted del free).trans ((unchanged pop).trans origin.index)
  have copy := (moved move).trans ((unchanged path).trans ((unchanged starts).trans drop))
  exact (unchanged last).trans ((deleted target reply).trans ((unchanged publish).trans copy))

/-- The original digest publication keeps the fourth payload slot available. -/
theorem Stacked.index (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out) :
    VerifySequencePool.index t.mem = 3 :=
  run.indexFrom origin.history

/-- The two prior allocations and the new digest all lie before
the allocator's next payload slot. -/
theorem HandlerHistory.earlier
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Earlier live [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨_, _, _, _, earlier, _⟩ := origin
  exact (earlier sa kb).append (data := Hash160.hash160 key) (by simp)
    (by rw [Hash160.hash160_length]; decide)

/-- The original hash call leaves the same three allocated slots. -/
theorem FromHandler.earlier
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Earlier live [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] :=
  origin.history.earlier sa kb

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
