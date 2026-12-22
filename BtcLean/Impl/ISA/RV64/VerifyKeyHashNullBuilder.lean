import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullCall

/-!
  # The RV64 signature builder with two null source pointers

  The operation still copies the complete locking script and calls the
  same linked builder. The first stack slot remains a null vector.

  Checked claims:
  * The builder receives the measured vector header, private destination
    and link after the checked EvalChecksig stores.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached builder receives the signature slot and a new script object. -/
structure NullBuilder (hash : List UInt8) (array : Word) (t b : State) (bits : Word) : Prop where
  /-- The signature helper takes finitely many checked steps to this call. -/
  trace : CheckedTrace permissions t b
  /-- The PC and saved link name the builder and its continuation. -/
  call : b.pc = coreRV64BuildSignatureScriptBase ∧ b.regs 1 = coreRV64EvalCheckSigBase + 388
  /-- The first argument is the second CScript and the second argument is the signature. -/
  args : b.regs 10 = checkFrame + 88 ∧ b.regs 11 = array
  /-- Both global registers retain their original values. -/
  globals : b.regs 3 = t.regs 3 ∧ b.regs 4 = t.regs 4
  /-- The helper keeps its frame, vector addresses and checker arguments. -/
  liveRegs : CheckLive array b.regs bits
  /-- The saved link, nonvolatile registers and guard remain available. -/
  saved : CheckSaved t.regs b.mem
  /-- The writes are confined to the private helper frame. -/
  frame : Framed t.mem b.mem checkFrame 240
  /-- The stored version is zero and the script length is 25. -/
  lengths : CheckLengths b.mem
  /-- The script bytes are precisely the original P2PKH program. -/
  code : Core.ScriptRange b.mem (checkFrame + 56) (checkFrame + 81)
    (118 :: 169 :: 20 :: (hash ++ [136, 172]))
  /-- The builder destination starts empty. -/
  blank : BlankPush b.mem
  /-- The linked text and constants remain mapped at builder entry. -/
  image : ImageAt hash b.mem

/-- The null vector occupies the same CHECKSIG slot as any signature. -/
theorem NullSigCall.builder (h : NullSigCall hash key address array s t bits)
    (size : hash.length = 20) : ∃ b, NullBuilder hash array t b bits := by
  have text := h.image.mapped size (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨u, init, site, liveAt, start, stop, gp, tp, saved, localFrame⟩ :=
    saveCheck (bits := bits) (r := t.regs) (old := s.mem) (version := s.regs 21)
      (array := array) text ex (by rw [← h.args.1]; exact h.args)
      (by rw [← h.args.1]; exact h.context)
      h.cell h.guard
  rw [← h.args.1] at init
  have code := init.mapped text ex.2
  obtain ⟨v, ready, copyPC, liveAtCopy, gp1, tp1, cursor, lengths, changed⟩ :=
    startCheckCopy code ex liveAt start stop
  rw [← site] at ready
  have loaded := ready.mapped code ex.2
  obtain ⟨w, path, callPC, liveAtCall, gp2, tp2, copied⟩ :=
    copyCheckScript loaded ex liveAtCopy cursor
  rw [← copyPC] at path
  obtain ⟨b, jump, pc, link, dst, src, same, blank, writes⟩ :=
    jumpToBuilder (path.mapped loaded ex.2) ex liveAtCall
  rw [← callPC] at jump
  have trace := ((init.trans ready).trans path).trans jump
  have image := h.image.trace trace
  have lower := checkLower changed copied.1 writes
  have frame : Framed t.mem b.mem checkFrame 240 :=
    fun a n gap => (lower _ _ (by simpa using gap.storeField 0 120 (by decide))).trans
      (localFrame a n gap)
  refine ⟨b, trace, ⟨pc, link⟩, ⟨dst, src⟩,
    ⟨(same 3 (by decide)).trans (gp2.trans (gp1.trans gp)),
      (same 4 (by decide)).trans (tp2.trans (tp1.trans tp))⟩, ?_,
    saved.after lower, frame, lengths.after copied.1 writes,
    inlineLock (h.image.trace (init.trans ready)) size copied writes,
    blank, image⟩
  simpa (disch := decide) only [CheckLive, same] using liveAtCall

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
