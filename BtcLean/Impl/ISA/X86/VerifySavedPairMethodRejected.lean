import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRoute
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReturn

/-!
  # A malformed key returns to the reached virtual link

  The shape check rejects before the first copy. The method
  therefore touches only its own register saves and guard. The
  same pushed link returns to the helper at +716.

  Checked claims:
  * The method returns zero, restores all six saved registers,
    and preserves the original key, signature and script.
  * The restored R13 still carries the selected consensus flags.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

/-- A malformed key follows the checked shape decision through
the rejecting epilogue and RET with the actual saved registers. -/
structure MethodRejected (hash signature key : List UInt8)
    (ptr address array : Word) (entry back : State) : Prop where
  /-- The checked return starts after the key tag and size test. -/
  path : ∃ t, KeyChecked hash signature key ptr address array entry t ∧
    Returns permissions t (· = back)
  /-- The virtual link is restored and RAX is zero. -/
  result : back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = 0
  /-- The method stored only its saved registers and guard. -/
  mem : back.mem = checkerSaves entry
  /-- The original stack, segment base and direction are restored. -/
  frame : back.regs 4 = helperSP ∧ back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- All six saved registers retain their incoming values. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → back.regs j = entry.regs j
  /-- The checked encoding byte remains true in the local spill. -/
  success : readLE back.mem (helperSP + 8) 1 = 1
  /-- Both operands and the post-deletion script remain readable. -/
  memory : CheckerData hash signature key array ptr address back.mem

/-- A malformed key leads to a checked false return through the
link installed by the same indirect call. -/
theorem AtMethod.reject
    (start : AtMethod flags hash signature key ptr address array result entry)
    (h : KeyChecked hash signature key ptr address array entry t)
    (bad : ¬ Spend.HasKeyShape key) (size : hash.length = 20) :
    ∃ back, MethodRejected hash signature key ptr address array entry back := by
  have call := start.call
  have pc := h.reject bad
  have code := (h.memory.source.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, z, path, next, tls, mem, zero, bp⟩ :=
    Eval.Checker.failure (f := t.flags) (r := t.regs) (fs := t.fsBase) code ex
  rw [← pc] at path
  have trace : CheckedTrace permissions t z := path
  have same := mem.trans h.mem
  have seg := tls.trans h.frame.2.2
  obtain ⟨link, one, guard⟩ := call.savedWords
  rw [← same] at link one guard
  obtain ⟨before, back, steps, decoded, ret, site, frame, fs, rsp, value, bx, a, b, c, d, fp, _⟩ :=
    Eval.Checker.finish (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex
      (bp.trans h.frame.1) (readable (by decide))
      (by rw [seg]; exact readable (by decide)) (by rw [seg]; exact guard)
      (by rw [link]; decide)
  rw [← next] at steps
  have through : CheckedTrace permissions t back := trace.trans (steps.tail ret)
  obtain ⟨_, loaded, tail⟩ := h.path
  have all : CheckedTrace permissions entry back := loaded.path.trans (tail.trans through)
  refine ⟨back, ⟨t, h, before, back, trace.trans steps, decoded, ret, rfl⟩,
    ⟨site.trans link, value.trans zero⟩, frame.trans same,
    ⟨rsp, fs.trans seg, all.direction.trans call.frame.2.2⟩, ?_, by rw [frame]; exact one,
    (frame.trans mem).symm ▸ h.memory⟩
  obtain ⟨r3, r12, r13, r14, r15, r5⟩ := checkerSaved entry
  rw [← same] at r3 r12 r13 r14 r15 r5
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans r3
  · exact fp.trans r5
  · exact a.trans r12
  · exact b.trans r13
  · exact c.trans r14
  · exact d.trans r15

omit supplied in
/-- A rejected method changes only the checker saves inside the
nested scratch area. All retained caller reads survive. -/
theorem methodSavesKept (entry : State) : CheckKeeps entry.mem (checkerSaves entry) :=
  fun a n _ gap => checkerGuardFrame entry a n (gap.storeField 3656 216 (by decide))

/-- The checker restores the original flag word and preserves
the original verifier and saved pair on the malformed-key path. -/
theorem MethodRejected.caller
    (h : MethodRejected hash signature key ptr address array entry back)
    (start : AtMethod flags hash signature key ptr address array result entry)
    (held : CheckCaller flags signature key origin entry.mem) :
    back.regs 13 = Eval.Consensus.argument flags ∧
      CheckCaller flags signature key origin back.mem := by
  rw [h.mem]
  exact ⟨(h.kept 13 (by decide)).trans start.kept.2.1, held.after (methodSavesKept entry)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
