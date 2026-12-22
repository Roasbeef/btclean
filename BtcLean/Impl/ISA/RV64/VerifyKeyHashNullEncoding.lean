import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullEncodingSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66KeyCall

/-!
  # The two RV64 encoding returns for OP_0

  The encoding rule explicitly accepts the null signature vector,
  including under DERSIG. The next call checks the public key with the
  same flags. Neither call decides whether the signature verifies.

  Checked claims:
  * The signature check returns one without requiring any source byte.
  * The key encoding check returns one with the original caller intact.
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
open Bip66

variable {flags : Flags} {a : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The null interval satisfies the encoding check for every consensus
flag word without any allocation or read at address zero. -/
theorem NullSigCall.signatureEncoding
    (h : NullSigCall hash key address array s t (argument flags))
    (pc : a.pc = coreRV64CheckSignatureEncodingBase)
    (link : a.regs 1 = coreRV64EvalCheckSigBase + 494)
    (arg : a.regs 10 = array) (mode : a.regs 11 = argument flags)
    (status : a.regs 12 = 0x4000) (args : Arguments flags array a.regs)
    (memory : NullMemory hash t a.mem) (size : hash.length = 20) :
    Returns permissions a (fun back =>
      back.pc = coreRV64EvalCheckSigBase + 494 ∧ back.regs 10 = 1 ∧
      Arguments flags array back.regs ∧ NullMemory hash t back.mem ∧
      GlobalRegs a.regs back.regs) := by
  obtain ⟨caller, image⟩ := Bip66.loaded memory.image size
  have header := h.header (memory.nested (encodingInside (signatureSpills_first _ a.regs)))
  have entry := returns_encoding (xs := []) caller image args.1 mode status
    (arg.symm ▸ header) (fun pos => (Nat.not_lt_zero _ pos).elim) (by decide)
    (memory.image.field size rfl (by decide)) memory.guard (by rw [link]; decide)
  rw [← pc] at entry
  obtain ⟨pre, back, path, ret, last, loc, keep, _, ok, heap, frame, same⟩ := entry
  have pass : allowed flags [] = true := by simp [allowed, required]
  rw [pass, ite_eq_left rfl] at ok
  rw [pass, report, ite_eq_left rfl] at same
  exact ⟨pre, back, path, ret, last, loc.trans link, ok, args.restored keep,
    same.symm ▸ memory.after frame, GlobalRegs.of_restored keep⟩

/-- The key encoder's actual return preserves the null-vector caller
and reaches the virtual dispatch site with the success bit set. -/
theorem NullMemory.keyEncoding (pc : s.pc = coreRV64CheckPubKeyEncodingBase)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 508)
    (mode : s.regs 11 = argument flags) (live : Arguments flags array s.regs)
    (memory : NullMemory hash u s.mem) (size : hash.length = 20) :
    Returns permissions s (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 508 ∧ t.regs 10 = 1 ∧ Arguments flags array t.regs ∧
      NullMemory hash u t.mem ∧ GlobalRegs s.regs t.regs) := by
  have mapped := memory.image.mapped size (imageIndex coreRV64CheckPubKeyEncodingBase)
    rfl (by decide +kernel)
  have ex := executable .keyEncoding (by decide +kernel)
  obtain ⟨a, path, loc, stack, cell, ok, keep, mem⟩ :=
    Bip66.keyEncoding mapped ex live.1 mode (memory.image.field size rfl (by decide)) memory.guard
  rw [← pc] at path
  have frame : Framed s.mem a.mem deleteScratch 336 :=
    mem.symm ▸ keySpills_frame _ s.regs
  have saved : readLE a.mem (checkFrame + -24) 8 = 0xc0ffee ∧
      readLE a.mem (checkFrame + -8) 8 = s.regs 1 := by
    rw [mem]
    simp (disch := decide) only [keySpills, store64, DisjointRead.read_field,
      Scan.read_eight, true_and]
  obtain ⟨pre, t, trace, decoded, step, site, restore, pass, same⟩ :=
    returnKeyEncoding (path.mapped mapped ex.2) ex live.1 (by rw [link]; decide)
      stack cell ok keep saved.1 saved.2 (memory.after frame).guard
  rw [← loc] at trace
  rw [← same] at frame
  exact ⟨pre, t, path.trans trace, decoded, step, site.trans link, pass, live.restored restore,
    memory.after frame, GlobalRegs.of_restored restore⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
