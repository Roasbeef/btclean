import BtcLean.Impl.ISA.X86.VerifyUnlockDispose

/-!
  # The saved checker words after sized delete

  Each saved read is part of the live set and misses all the
  temporary writes. This covers the callee frame, the thread guard
  and the caller's encoding result byte.

  Checked claims:
  * The verifier and release preserve all checker and caller spills.
  * The checked helper link, guard, encoding byte and six original
    register values can be read from the reached memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- The copy path uses the original checked entry and the service
response to the allocation that was shortened for verification. -/
def RejectedCopy [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t z entry back : State) : Prop :=
  CopiedHashCall hash signature key ptr address array method v u entry t ∧
    ∃ q, ReleasedCopy signature key ptr address array z q ∧ Returns permissions q (· = back)

/-- At the response the checker can read all the same live words
outside the original 1176-byte nested area as at entry after saving. -/
theorem LegacyHashReturn.changes
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (start : CopiedHashCall (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array method v u entry t)
    (good : Spend.HasKeyShape key)
    (failed : VerifyFailed y z) (release : ReleasedCopy signature key ptr address array z q) :
    letI := Core.Legacy.caller tx i coin
    CheckerChanges (some (RejectedCopy hash signature key ptr address array method v u t z))
      entry q.mem := by
  intro a k area gap
  rw [release.frame a k (gap.storeField 1016 24 (by decide)),
    failed.frame a k (gap.storeField 0 1024 (by decide))]
  exact h.saved start good a k area gap

/-- The response still has the same caller's inputs, script code
and live data after both the verifier and the deletion service. -/
theorem LegacyHashReturn.afterRelease
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (failed : VerifyFailed y z) (release : ReleasedCopy signature key ptr address array z q)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData (supplied := Core.Legacy.caller tx i coin) hash signature key array ptr address
      q.mem := by
  let _ := Core.Legacy.caller tx i coin
  apply h.memory.belowHelper _ size bound
  intro a k gap
  rw [release.frame a k (gap.storeField 3648 24 (by decide)),
    failed.frame a k (gap.storeField 2632 1024 (by decide))]

/-- The seven actual saved words, the helper link and the success
byte survive the nested work of the copying path. -/
theorem CheckerChanges.saved {deep : Bool} {route : State → State → Prop} {m : Memory}
    {result : State} (h : CheckerChanges (some route) entry m deep)
    (call : CheckerCall array result entry) :
    readLE m (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 ∧
    readLE m (helperSP + 8) 1 = 1 ∧
    readLE m (checkerSP + 152#64) 8 = readLE m (0x6000 + 40) 8 ∧
    readLE m (checkerSP + 168) 8 = entry.regs 3 ∧
    readLE m (checkerSP + 176) 8 = entry.regs 12 ∧
    readLE m (checkerSP + 184) 8 = entry.regs 13 ∧
    readLE m (checkerSP + 192) 8 = entry.regs 14 ∧
    readLE m (checkerSP + 200) 8 = entry.regs 15 ∧
    readLE m (checkerSP + 208) 8 = entry.regs 5 := by
  change ∀ a k, Span live a k → CheckerGap deep 1176 a k →
    readLE m a k = readLE (checkerSaves entry) a k at h
  simp (disch := first | exact held (by decide) |
    cases deep <;> exact separate (by decide) (by decide) (by decide)) only [h]
  obtain ⟨link, ok, guard⟩ := call.savedWords
  exact ⟨link, ok, guard, checkerSaved entry⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
