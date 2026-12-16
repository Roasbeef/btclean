import BtcLean.Impl.ISA.X86.VerifyUnlockStrictFrame
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictReset

/-!
  # Joining both strict DER reset reasons

  An oversized field can bypass the populated call. A fitting
  field outside the order takes that call and then fails its test.

  Checked claims:
  * Either cause reaches the same reset stores with the loaded
    context, original result address and verifier frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- Every route to a reset runs the checked prefix and supplies the
actual context address before the clearing stores. -/
theorem StrictFrame.resetPoint [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictFrame b e t) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20) (top : t.regs 4 = derSP)
    (reason : (t.pc = coreAMD64ParseDerLaxBase + 367 ∨
      t.pc = coreAMD64ParseDerLaxBase + 848 ∧ t.regs 1 = 1) ∨
      t.pc = coreAMD64ParseDerLaxBase + 782 ∧ (t.regs 0).truncate 32 = 0) :
    ∃ c, CheckedTrace permissions t c ∧ StrictFrame b e c ∧
      c.pc = coreAMD64ParseDerLaxBase + 374 ∧ c.regs 4 = derSP ∧
      c.regs 7 = coreAMD64SecpContextBase := by
  have images := (source.afterVerifier (nestedFrame entry.frame h.frame)).parsers size
  have load (u : State) (path : CheckedTrace permissions t u)
      (pc : u.pc = coreAMD64ParseDerLaxBase + 367)
      (regs : u.regs = t.regs) (mem : u.mem = t.mem) (fs : u.fsBase = t.fsBase) :
      ∃ c, CheckedTrace permissions t c ∧ StrictFrame b e c ∧
        c.pc = coreAMD64ParseDerLaxBase + 374 ∧ c.regs 4 = derSP ∧
        c.regs 7 = coreAMD64SecpContextBase := by
    obtain ⟨_, c, ran, site, heap, thread, out⟩ :=
      loadReset (r := u.regs) (f := u.flags) (fs := u.fsBase) images.der.1 images.der.2
        images.slot.2 images.slot.1
    rw [← pc, ← mem] at ran
    have trace : CheckedTrace permissions t c := path.trans ran
    rw [regs] at out
    refine ⟨c, trace, h.advance trace (by rw [heap]; exact fun _ _ _ => rfl)
      ?_ ?_ ?_ ?_ (thread.trans fs), site, ?_, ?_⟩
    all_goals rw [out]
    all_goals first | rfl | exact top
  rcases reason with (site | ⟨site, flag⟩) | ⟨site, bad⟩
  · exact load t .refl site rfl rfl rfl
  · obtain ⟨_, c, path, pc, mem, fs, ctx, rsp, a12, a13, a14, a15⟩ :=
      markedReset (f := t.flags) (fs := t.fsBase) images.der.1 images.der.2
        images.slot.2 images.slot.1 flag
    rw [← site] at path
    have step : CheckedTrace permissions t c := path
    exact ⟨c, step, h.advance step (by rw [mem]; exact fun _ _ _ => rfl)
      a12 a13 a14 a15 fs, pc, rsp.trans top, ctx⟩
  obtain ⟨_, u, path, pc, mem, fs, regs⟩ :=
    failedCompact (f := t.flags) (fs := t.fsBase) images.der.1 images.der.2 bad
  rw [← site] at path
  exact load u path pc regs mem fs

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
