import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullCopied
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullInterval
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullResult

/-!
  # Both RV64 checker rejections for OP_0

  An unsupported public key returns false directly. A supported tag
  and length cause the measured key copy. The resulting checker then
  reads the two null signature pointers, skips signature allocation and
  returns through the same checked failure block.

  Checked claims:
  * Both branches return zero along their linked instruction paths.
  * Both restore the helper's caller without a cryptographic service.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

open BtcLean.Script (Flags)

variable {flags : Flags} {first : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The shared failure block returns false to the original checker link
and restores all nonvolatile registers. -/
theorem NullChecker.failure (h : NullChecker flags hash array t w)
    (size : hash.length = 20) (run : CheckedTrace permissions first v)
    (pc : v.pc = coreRV64CheckECDSASignatureBase + 106) (regs : CheckerLive w.regs v.regs)
    (saved : CheckerSaved w.regs v.mem) (memory : NullMemory hash t v.mem) :
    Returns permissions first (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored w.regs u.regs ∧ NullMemory hash t u.mem) := by
  have code := memory.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    rfl (by decide +kernel)
  obtain ⟨link, _, _, _, _, _, _, live⟩ := h.args
  obtain ⟨pre, u, trace, decoded, step, loc, keep, result, mem⟩ :=
    returnBadKey code h.access regs saved live.1 (by rw [link]; decide) memory.guard
  rw [← pc] at trace
  exact ⟨pre, u, run.trans trace, decoded, step, loc.trans link, result, keep,
    mem.symm ▸ memory⟩

/-- After the key copy, its measured tag retest and the zero signature
interval lead to the original false return with the frame intact. -/
theorem NullCopied.reject {tag : UInt8} {rest : List UInt8}
    (copied : NullCopied hash (tag :: rest) address t w out)
    (h : NullChecker flags hash array t w)
    (call : NullSigCall hash (tag :: rest) address array s t (Bip66.argument flags))
    (size : hash.length = 20) (good : Spend.HasKeyShape (tag :: rest)) :
    Returns permissions out (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored w.regs u.regs ∧ NullMemory hash t u.mem) := by
  have code := copied.memory.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  obtain ⟨a, tests, pc, held, same⟩ := checkerRetest code h.access copied.held copied.bytes good
  rw [← copied.pc] at tests
  have vector := call.header copied.memory.frame
  have ptrSig : a.regs 9 = array := held.2.2.1.trans h.args.2.2.1
  rw [← same, ← ptrSig] at vector
  obtain ⟨v, clear, loc, live, writes⟩ := checkerNullInterval (tests.mapped code h.access.2)
    h.access held vector
  rw [← pc] at clear
  rw [same] at writes
  have frame : Framed out.mem v.mem deleteFrame 224 :=
    fun _ _ gap => writes _ _ (gap.storeField 0 32 (by decide))
  have saved : CheckerSaved w.regs v.mem := by
    unfold Framed at writes
    simpa (disch := exact away (by decide)) only [CheckerSaved, writes] using copied.saved
  exact h.failure size (tests.trans clear) loc live saved
    (copied.memory.after (checkerInside frame))

/-- Every nonempty key within the element bound leads to an actual
false return for the empty signature. No shape hypothesis is required. -/
theorem NullChecker.reject (h : NullChecker flags hash array t w)
    (call : NullSigCall hash key address array s t (Bip66.argument flags))
    (size : hash.length = 20) (pos : 0 < key.length) (bound : key.length ≤ 520) :
    ∃ u, NullCheckerPath w u ∧ u.pc = coreRV64EvalCheckSigBase + 530 ∧
      u.regs 10 = 0 ∧ GetOp.Restored w.regs u.regs ∧ NullMemory hash t u.mem := by
  cases key with
  | nil => simp at pos
  | cons tag rest =>
    by_cases good : Spend.HasKeyShape (tag :: rest)
    · obtain ⟨out, copied⟩ := h.copyKey call size good
      obtain ⟨a, path, site, transfer⟩ := copied.path
      obtain ⟨pre, u, run, ret, last, result⟩ := copied.reject h call size good
      have header := call.keyHeader h.memory.frame
      rw [← h.args.2.2.2.1] at header
      exact ⟨u, .inr ⟨a, out, address, _, header, path, site, transfer,
        pre, u, run, ret, last, rfl⟩, result⟩
    obtain ⟨v, path, pc, live, _, saved, memory⟩ := h.inspect call size bound
    rw [Spend.HasKeyShape] at good
    rw [ite_eq_right good] at pc
    obtain ⟨pre, u, run, ret, last, result⟩ := h.failure size path pc live saved memory
    exact ⟨u, .inl ⟨pre, u, run, ret, last, rfl⟩, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
