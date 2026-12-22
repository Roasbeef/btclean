import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullChecker
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCopied

/-!
  # The checker reads the original RV64 public key

  The second vector is nonempty and has its own backing allocation.
  The null first vector still occupies a full header slot. Reading the
  tag and comparing the key length decides which checker block runs.

  Checked claims:
  * The original key supplies its checked bytes and copy permissions.
  * The checker reaches the measured key-length decision with the
    null slot, locking program and caller frame intact.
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

/-- The second stack item supplies the complete copy range and all
required read permissions, independently of the null first slot. -/
theorem NullSigCall.keyInput (h : NullSigCall hash key address array s t bits)
    (frame : Framed t.mem m deleteScratch 576)
    (pos : 0 < key.length) (bound : key.length ≤ 520) : PayloadInput m address key := by
  obtain ⟨contents, owned, _⟩ := h.entries frame
  have fresh := owned.fresh (ptr := address) (by simp) pos
  have fits := fresh.2.2.2.1
  refine ⟨pos, fresh.1.2.1, ⟨?_, by omega, contents.tail.head.2⟩, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : key.length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact fun _ _ span => (fresh.apart span).flip

/-- The tag and length select either the linked key copy or the
false return block, and both preserve the saved caller. -/
theorem NullChecker.inspect {tag : UInt8} {rest : List UInt8}
    (h : NullChecker flags hash array t w)
    (call : NullSigCall hash (tag :: rest) address array s t (Bip66.argument flags))
    (size : hash.length = 20) (bound : (tag :: rest).length ≤ 520) :
    CheckedArrives permissions w (fun u =>
      u.pc = coreRV64CheckECDSASignatureBase +
        (if (tag :: rest).length = Spend.keySize tag then 146 else 106) ∧
      CheckerLive w.regs u.regs ∧
      (Spend.HasKeyShape (tag :: rest) → u.regs 16 = address ∧
        u.regs 12 = word (tag :: rest).length ∧ u.regs 8 = w.regs 10 ∧
        u.regs 9 = w.regs 11 ∧ u.regs 19 = w.regs 13 ∧ u.regs 18 = w.regs 14) ∧
      CheckerSaved w.regs u.mem ∧ NullMemory hash t u.mem) := by
  obtain ⟨_, _, _, arg, _, _, _, live⟩ := h.args
  have header := call.keyHeader h.memory.frame
  obtain ⟨a, start, pc, regs, mem⟩ :=
    checkerStart h.mapped h.access live.1 (arg.symm ▸ header) (by simp) bound
      (h.memory.image.field size rfl (by decide)) h.memory.guard
  rw [← h.pc] at start
  have frame : Framed w.mem a.mem deleteFrame 224 :=
    mem.symm ▸ checkerSpills_frame _ w.regs
  have inputs := h.memory.after (checkerInside frame)
  obtain ⟨read, first⟩ := call.keyTag inputs.frame bound
  obtain ⟨v, steps, loc, hold, good, same⟩ :=
    checkerShape (start.mapped h.mapped h.access.2) h.access regs read first (by simp) bound
  rw [← pc] at steps
  exact ⟨v, start.trans steps, loc, hold, good,
    (same.trans mem).symm ▸ checkerSpills_words _ w.regs, same.symm ▸ inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
