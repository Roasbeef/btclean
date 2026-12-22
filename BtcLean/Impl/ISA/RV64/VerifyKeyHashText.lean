import BtcLean.Impl.ISA.RV64.VerifyKeyHashSha
import BtcLean.Impl.ISA.RV64.EvalHashClear

/-!
  # The RV64 Core hash images at the caller

  The hash helpers come from the same loaded ELF as the two
  interpreter calls. The original locking script and the vector
  allocations leave their instruction bytes intact.

  Checked claims:
  * All six linked images survive the two scripts through the
    digest allocation and fill.
  * A checked trace preserves their original addresses and bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (imageIndex regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (clearWords published retained)
open Eval.Payload.Sequence (protect protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept text)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}

/-- Each constructor and both methods are present at the linked
address in executable, caller-protected memory. -/
structure HashText (m : Memory) : Prop where
  /-- The RIPEMD-160 constructor is executable. -/
  ripemd160Ctor : LoadedText permissions live m sp (regs 15)
    coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor
  /-- The RIPEMD-160 Write method is executable. -/
  ripemd160Write : LoadedText permissions live m sp (regs 15)
    coreRV64Ripemd160WriteBase coreRV64Ripemd160Write
  /-- The RIPEMD-160 Finalize method is executable. -/
  ripemd160Finalize : LoadedText permissions live m sp (regs 15)
    coreRV64Ripemd160FinalizeBase coreRV64Ripemd160Finalize
  /-- The SHA-256 constructor is executable. -/
  sha256Ctor : LoadedText permissions live m sp (regs 15)
    coreRV64Sha256CtorBase coreRV64Sha256Ctor
  /-- The SHA-256 Write method is executable. -/
  sha256Write : LoadedText permissions live m sp (regs 15)
    coreRV64Sha256WriteBase coreRV64Sha256Write
  /-- The SHA-256 Finalize method is executable. -/
  sha256Finalize : LoadedText permissions live m sp (regs 15)
    coreRV64Sha256FinalizeBase coreRV64Sha256Finalize

/-- A checked execution segment preserves every helper image. -/
theorem HashText.after {s u : State} (before : HashText s.mem)
    (path : CheckedTrace permissions s u) : HashText u.mem := by
  have same {a image} (part : LoadedText permissions live s.mem sp (regs 15) a image) :
      LoadedText permissions live u.mem sp (regs 15) a image :=
    ⟨path.mapped part.1 part.2.1.2, part.2⟩
  exact ⟨same before.ripemd160Ctor, same before.ripemd160Write, same before.ripemd160Finalize,
    same before.sha256Ctor, same before.sha256Write, same before.sha256Finalize⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publishing the fill preserves all constructor and method images
loaded at the supplied hash entry. -/
theorem BufferAt.helpersFrom {start : State → Prop} {u : State} (size : hash.length = 20)
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out start)
    (h : DigestInput hash signature key ptr address array fresh t)
    (ready : Published t out back u array) : HashText u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  have same {a image} (part : LoadedText permissions live
      (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172])))
      sp (regs 15) a image) (clear : DisjointRead 0x2000 4096 a image.size) :
      LoadedText permissions live u.mem sp (regs 15) a image := by
    refine ⟨?_, part.2⟩
    have loaded := h.maps part clear
    have apart := part.2.2.1.2.1.storeField 816 24 (by decide)
    obtain ⟨_, _, _, _, _, mem, _⟩ := ready
    rw [mem]
    intro i hi
    have fit : i + 1 ≤ image.size := hi
    have eq := retained space frame (protectSpan (part.2.2.2.field i 1 fit)) (apart.field i 1 fit)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (loaded i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  refine ⟨same (text small .ripemd160Ctor (imageIndex coreRV64Ripemd160CtorBase)
      rfl (by decide +kernel)) ?_,
    same (text small .ripemd160Write (imageIndex coreRV64Ripemd160WriteBase)
      rfl (by decide +kernel)) ?_,
    same (text small .ripemd160Finalize (imageIndex coreRV64Ripemd160FinalizeBase)
      rfl (by decide +kernel)) ?_,
    same (text small .sha256Ctor (imageIndex coreRV64Sha256CtorBase) rfl (by decide +kernel)) ?_,
    same (text small .sha256Write (imageIndex coreRV64Sha256WriteBase) rfl (by decide +kernel)) ?_,
    same (text small .sha256Finalize (imageIndex coreRV64Sha256FinalizeBase)
      rfl (by decide +kernel)) ?_⟩
  all_goals exact Core.SplitScript.apart (by decide +kernel)

/-- The actual scriptSig, copied key and zeroed digest leave all
six constructor and method images loaded at SHA-256 setup. -/
theorem BufferAt.helpers {u : State} (size : hash.length = 20)
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out)
    (ready : Published t out back u array) : HashText u.mem :=
  buffer.helpersFrom size buffer.1.inputs ready

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
