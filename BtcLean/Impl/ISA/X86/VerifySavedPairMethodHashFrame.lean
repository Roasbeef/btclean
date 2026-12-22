import BtcLean.Impl.ISA.X86.VerifySavedPairMethodHash

/-!
  # The original caller at the flagged SignatureHash entry

  R13 now names the shortened signature. Its incoming value is still
  in the checker frame, so the epilogue can recover the exact consensus
  word. The copy also preserved the saved P2SH operands above the heap slots.

  Checked claims:
  * The protected caller fields and saved stack survive the hash request.
  * The saved flags, return link and thread guard have their original values.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t : State}

variable [supplied : Core.CallerMemory (BitVec 64)] {method : UInt8}

/-- The hash entry retains the outer caller and every live read outside
the hash arguments, signature header and copied public key. -/
theorem MethodHash.frame
    (h : MethodHash flags hash signature key ptr address method origin target u t)
    (good : Spend.HasKeyShape key) :
    ∃ result entry, MethodRoute flags hash signature key ptr address origin target u result entry ∧
      CheckKeeps entry.mem t.mem ∧
      ∀ a n, Span live a n → DisjointRead (checkerSP - 24) 176 a n →
        readLE t.mem a n = readLE (checkerSaves entry) a n := by
  obtain ⟨result, entry, z, req, alloc, setup, s, route, copied, fresh,
    ready, transfer, protectedCopy, call⟩ := h.path
  obtain ⟨tested, checked, _, written⟩ := copied.path
  have fit := methodKeyFits good
  have before (a n) (away : DisjointRead (checkerSP - 24) 176 a n) :
      readLE setup.mem a n = readLE (checkerSaves entry) a n := by
    rw [ready.writes _ _ (away.storeField 24 40 (by decide)),
      fresh.frame _ _ (away.storeField 16 48 (by decide)),
      written _ _ (away.storeField 104 key.length (by omega)), checked.mem]
  refine ⟨result, entry, route, ?_, ?_⟩
  · intro a n area gap
    rw [hashFrame call.call _ _ (gap.storeField 3632 56 (by decide)),
      protectedCopy _ _ area gap, before a n (gap.storeField 3632 176 (by decide))]
    exact checkerGuardFrame entry a n (gap.storeField 3656 216 (by decide))
  intro a n area gap
  obtain ⟨beforeMove, link, keep⟩ := transfer.frame
  rw [hashFrame call.call _ _ (gap.storeField 0 56 (by decide)),
    keep.read (survivorSpan area), link _ _ (gap.storeField 16 8 (by decide))]
  exact before a n gap

/-- The original caller, the saved consensus flag word, the checker's
return link and its thread guard survive the entire path to SignatureHash. -/
theorem MethodHash.caller
    (h : MethodHash flags hash signature key ptr address method origin target u t)
    (good : Spend.HasKeyShape key) :
    CheckCaller flags signature key origin t.mem ∧
      readLE t.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
      readLE t.mem (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 ∧
      readLE t.mem (checkerSP + 152) 8 = readLE t.mem (0x6000 + 40) 8 := by
  obtain ⟨result, entry, ⟨_, _, _, _, gate, caller⟩, keeps, read⟩ := h.frame good
  obtain ⟨link, _, guard⟩ := gate.call.savedWords
  refine ⟨caller.after keeps, ?_, ?_, ?_⟩
  · rw [read (checkerSP + 184) 8 (held (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact (checkerSaved entry).2.2.1.trans gate.kept.2.1
  · rw [read (checkerSP + 216) 8 (held (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact link
  rw [read (checkerSP + 152) 8 (held (by decide))
    (separate (by decide) (by decide) (by decide)),
    read (0x6000 + 40) 8 (held (by decide)) (separate (by decide) (by decide) (by decide))]
  exact guard

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
