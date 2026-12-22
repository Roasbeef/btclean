import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullReject
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagEntry

/-!
  # The checked RV64 CHECKSIG return for an empty signature

  The nil signature has a real stack header but no allocated payload.
  A matching P2PKH comparison enters CHECKSIG with this header and the
  nonempty key. The helper reports opcode success and writes false into
  the caller's decision slot. The caller still has to consume the items.

  Checked claims:
  * For every consensus flag word and every nonempty key of at most
    520 bytes, the linked checker and helper both return.
  * Only the private helper frames and the decision byte can change.
  * Neither key shape nor a signature verification answer is a premise.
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

/-- The false checker return stores a zero byte and returns successfully
to the interpreter with its original saved registers and guard. -/
theorem NullSigCall.publish (call : NullSigCall hash key address array s t (Bip66.argument flags))
    (size : hash.length = 20) (pc : u.pc = coreRV64EvalCheckSigBase + 530)
    (live : CheckLive array u.regs (Bip66.argument flags)) (one : u.regs 24 = 1)
    (value : u.regs 10 = 0) (fixed : GlobalRegs t.regs u.regs)
    (memory : NullMemory hash t u.mem) : ∃ v, HelperReturned false t u v := by
  have code := memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, path, loc, ok, stack, guard, gp, tp, mem⟩ :=
    publishResultWith false (Bip66.policies flags).2.1 code ex live one value
  rw [← pc] at path
  obtain ⟨saved, length, cell⟩ :=
    decisionPreserved (n := 25) false memory.saved memory.length memory.guard
  rw [← mem] at saved length cell
  have link := call.args.2.1
  obtain ⟨pre, v, steps, ret, last, site, keep, pass, same⟩ :=
    returnCheckSig (path.mapped code ex.2) ex call.args.2.2.1 (by rw [link]; decide)
      ok stack guard (fixed.trans ⟨gp, tp⟩) saved length (by decide) cell
  rw [← loc] at steps
  refine ⟨v, ⟨pre, v, path.trans steps, ret, last, rfl⟩, site.trans link,
    keep, pass, ?_, same.trans mem⟩
  rw [same, mem]
  simp [decisionMemory, readLE, storeLE]

/-- The actual CHECKSIG call with a null signature and a bounded nonempty
public key returns with a false signature decision under every consensus
flag word, preserving all other reads outside its helper frames. -/
theorem NullSigCall.finish
    (h : NullSigCall hash key address array s t (Flagged.registers flags 13))
    (size : hash.length = 20) (pos : 0 < key.length) (bound : key.length ≤ 520) :
    ∃ u v, NullSigResult t u v := by
  have mode : Flagged.registers flags 13 = Bip66.argument flags := (Flagged.masks flags).1
  rw [mode] at h
  obtain ⟨w, checker⟩ := h.checker size
  obtain ⟨u, run, pc, zero, restored, memory⟩ := checker.reject h size pos bound
  obtain ⟨link, _, first, second, _, _, one, args⟩ := checker.args
  have s8 : u.regs 24 = w.regs 24 := restored.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fixed := checker.globals.trans (GlobalRegs.of_restored restored)
  obtain ⟨v, returned⟩ :=
    h.publish size pc (args.restored restored) (s8.trans one) zero fixed memory
  obtain ⟨done, prefixPath, steps⟩ := checker.path
  have words := h.args.2.2.2.2.1
  have bitword := h.context.2.2.2.1
  exact ⟨u, v, ⟨done, w, prefixPath, steps, checker.pc, link, first.trans words.1.symm,
    second.trans words.2.1.symm, args.2.2.1.trans bitword.symm, run⟩,
    pc, zero, memory.frame, returned⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
