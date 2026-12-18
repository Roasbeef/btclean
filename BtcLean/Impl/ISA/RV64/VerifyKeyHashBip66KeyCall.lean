import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Key

/-!
  # The second RV64 encoding call

  EvalChecksig passes the second vector, the same flags, the
  base-version word and the original error pointer.

  Checked claims:
  * The second check restores the live arguments and returns one.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

/-- The successful first test passes the second vector and the
original error and signature-version references to the key test. -/
theorem callKey
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : Arguments flags array q) (ok : q 10 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩ (fun t =>
      t.pc = coreRV64CheckPubKeyEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 508 ∧
      t.regs 10 = array + 24 ∧ t.regs 11 = argument flags ∧ t.regs 12 = checkFrame + 20 ∧
      t.regs 13 = 0x4000 ∧ Arguments flags array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, version, mode, sig, pub, guard, err, result, checker⟩ := live
  rw [top]
  exact ⟨_, .refl, rfl, rfl, pub, mode, rfl, err,
    ⟨top, version, mode, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The consensus key encoding path returns to the next caller
instruction with one and preserves both original vectors. -/
theorem keyReturned (pc : s.pc = coreRV64CheckPubKeyEncodingBase)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 508)
    (mode : s.regs 11 = argument flags) (live : Arguments flags array s.regs)
    (memory : CodeMemory hash xs key ptr address array r s.mem)
    (size : hash.length = 20) :
    Returns permissions s (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 508 ∧ t.regs 10 = 1 ∧ Arguments flags array t.regs ∧
      CodeMemory hash xs key ptr address array r t.mem ∧
      Framed s.mem t.mem deleteScratch 336 ∧ GlobalRegs s.regs t.regs) := by
  have mapped := memory.image.mapped size (imageIndex coreRV64CheckPubKeyEncodingBase)
    rfl (by decide +kernel)
  have ex := executable .keyEncoding (by decide +kernel)
  obtain ⟨a, path, loc, stack, cell, ok, keep, mem⟩ :=
    keyEncoding mapped ex live.1 mode (memory.image.field size rfl (by decide)) memory.guard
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
      stack cell ok keep saved.1 saved.2 (memory.after frame size).guard
  rw [← loc] at trace
  rw [← same] at frame
  exact ⟨pre, t, path.trans trace, decoded, step, site.trans link, pass, live.restored restore,
    memory.after frame size, frame, GlobalRegs.of_restored restore⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
