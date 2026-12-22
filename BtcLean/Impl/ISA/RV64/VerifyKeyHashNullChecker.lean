import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullEncoding
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerImage

/-!
  # Core RV64 checker entry with the measured null vector

  The two encoder calls restore the same caller and flag word. The
  second return reaches the checker through its linked virtual table.
  No key format, parse result or checker reply is assumed.

  Checked claims:
  * The null signature reaches the pinned checker with its actual header.
  * The call preserves the inline locking script, both original slots
    and the caller's nonvolatile registers.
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

variable {flags : Flags}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker receives both input headers, the unchanged locking program
and the concrete flag word along the original two-encoder path. -/
structure NullChecker (flags : Flags) (hash : List UInt8) (array : Word)
    (t w : State) : Prop where
  /-- The builder, scan and encoding calls reach this exact checker. -/
  path : ∃ done, NullDeletePath t done ∧ CheckedTrace permissions done w
  /-- Control reaches the checker entry through the virtual dispatch. -/
  pc : w.pc = coreRV64CheckECDSASignatureBase
  /-- The checker receives the original vectors, base version and code. -/
  args : Bip66.Inputs flags array w.regs
  /-- Both fixed registers agree with the signature helper's caller. -/
  globals : GlobalRegs t.regs w.regs
  /-- The full checker image is mapped. -/
  mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature w.mem
  /-- All checker text is executable. -/
  access : TextAccess permissions coreRV64CheckECDSASignatureBase
    coreRV64CheckECDSASignature.size
  /-- The original caller and complete script remain available. -/
  memory : NullMemory hash t w.mem

/-- The two successful encoding returns and the actual vtable dispatch
enter the transaction checker for the original null signature. -/
theorem NullSigCall.checker
    (h : NullSigCall hash key address array s t (Bip66.argument flags))
    (size : hash.length = 20) : ∃ w, NullChecker flags hash array t w := by
  obtain ⟨done, u, prefixPath, start, pc, args, fixed, memory⟩ := h.encodingSite size
  have code := memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, first, loc, link, sig, flags₁, status, held, gp₁, same⟩ :=
    Bip66.call code ex args
  rw [← pc] at first
  obtain ⟨_, back, steps, _, last, site, ok, hold, inputs, gp₂⟩ :=
    h.signatureEncoding loc link sig flags₁ status held (same.symm ▸ memory) size
  have through := (start.trans first).trans (steps.tail last)
  have mapped := inputs.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨b, second, keyPC, keyLink, _, flags₂, _, _, kept, gp₃, mem⟩ :=
    Bip66.callKey mapped ex hold ok
  rw [← site] at second
  obtain ⟨_, c, run, _, ret, cursor, pass, saved, result, gp₄⟩ :=
    NullMemory.keyEncoding keyPC keyLink flags₂ kept (mem.symm ▸ inputs) size
  have path := (through.trans second).trans (run.tail ret)
  obtain ⟨vptr, method, _⟩ := result.image.checker size
  have image := result.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨w, jump, dest, live, gp₅, eq⟩ := Bip66.dispatch image ex saved pass vptr method
  rw [← cursor] at jump
  have globals := ((((fixed.trans gp₁).trans gp₂).trans gp₃).trans gp₄).trans gp₅
  have after : NullMemory hash t w.mem := eq.symm ▸ result
  exact ⟨w, ⟨done, prefixPath, path.trans jump⟩, dest, live, globals,
    after.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
      rfl (by decide +kernel), executable .checkECDSA (by decide +kernel), after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
