import BtcLean.Impl.ISA.RV64.VerifyKeyHashSupply
import BtcLean.Impl.ISA.RV64.VerifyVectorInverse

/-!
  # Allocation history for the commitment

  Checked claims:
  * DUP accounts for the first three allocation positions, including the null slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)

set_option maxRecDepth 65536

open VerifySequenceFixture (live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (tag unchanged deleted moved)
open Core.SequencePool (Earlier)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The duplicate grows a two-item stack. The second allocation
uses slot two and advances the private index to three. -/
theorem VectorHandlerHistory.index
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out) :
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

/-- Reusing a payload slot does not advance the allocator's
private index. The complete path leaves the next slot free. -/
theorem VectorStacked.indexFrom (run : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out) :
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

/-- The two prior allocations and the new digest all lie before
the allocator's next payload slot. -/
theorem VectorHandlerHistory.earlier
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Earlier live [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨_, _, _, _, earlier, _⟩ := origin
  exact (earlier sa kb).append (data := Hash160.hash160 key) (by simp)
    (by rw [Hash160.hash160_length]; decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
