import BtcLean.Impl.ISA.RV64.VerifyPassNumber
import BtcLean.Impl.ISA.RV64.VerifyReaderInputs

/-!
  # Live inputs to the second RV64 base evaluation

  Numeric allocation may change any byte outside the live set.
  The verifier and second interpreter need their images, the
  static guards, the error field and their shared canary.

  Checked claims:
  * The guard helper and initialized interpreter are available
    again after any prefix that preserves the specified live reads.
  * The loaded verifier prefix and the resolved memset import survive.
  * An empty locking script still has its original size field.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {bias sp low guard fn canary err a base : Word} {n : Nat}
  {live remaining : Word → Prop}

/-- These are the live regions needed across the two numeric
allocations and the eventual releases. -/
structure Legacy (p : Permissions) (live remaining : Word → Prop) (m : Memory)
    (bias sp low guard : Word) (r : Nat → Word) : Prop where
  /-- A byte protected through delete is also live during operator new. -/
  subset : ∀ a, remaining a → live a
  /-- The verifier text remains available for both calls. -/
  verifier : Span remaining (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size
  /-- The import stub stays live for the second pair of zero fills. -/
  stub : Span live (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size
  /-- Both pairs read the same resolved memset slot. -/
  slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8
  /-- The static initialization helper is still available. -/
  helper : Span live (bias + coreRV64EvalScriptBase + 0x20f40a) coreRV64GuardAcquire.size
  /-- The initialization bits stay live and outside the private frames. -/
  statics : ∀ off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word),
    Protected live sp low (r 15) (bias + coreRV64EvalScriptBase + off) 1
  /-- The interpreter can reload its guard slot. -/
  cell : Protected live sp low (r 15) (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8
  /-- The guard's value remains live until the final comparison. -/
  key : Span remaining guard 8
  /-- The prevector length is live during allocation. -/
  length : Protected live sp low (r 15) (r 11 + 28) 4
  /-- The caller owns the full outer frame through cleanup. -/
  frame : Span remaining sp 720
  /-- A supplied status word is live until return. -/
  status : r 15 ≠ 0 → Span remaining (r 15) 4
  /-- The linked sized delete routine is present until the second release. -/
  release : LoadedText p remaining m sp (r 15) (bias + coreRV64SizedDeleteBase)
    coreRV64SizedDelete

/-- The linked verifier prefix and import stub are both protected
from the allocations at the first interpreter. -/
theorem Legacy.prefix (h : Legacy p live remaining m bias sp low guard r)
    (ctx : Context p m bias sp (r 15) fn) (write : Span p.writable low 144) :
    Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size ∧
    Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size := by
  have fits : 0 + 612 ≤ coreRV64VerifyScript.size := by decide +kernel
  have span := region_span h.verifier fits
  rw [BitVec.add_zero] at span
  exact ⟨.ofText write ctx.exec (span.mono h.subset) ctx.safe,
    .ofText write ctx.library.exec h.stub ctx.library.safe⟩

/-- A live interpreter image and protected guard restore the warmed
interpreter after either kind of stack allocation. -/
theorem Legacy.restore (h : Legacy p live remaining m bias sp low guard r)
    (write : Span p.writable low 144)
    (image : Span live (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (gap : DisjointRead low 144 guard 8)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k) :
    Environment p heap (bias + coreRV64EvalScriptBase) sp (r 15) guard canary := by
  have init {off : Word} (member : off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word))
      (old : Eval.Initialized p m (child sp) (bias + coreRV64EvalScriptBase + off)) :
      Eval.Initialized p heap (child sp) (bias + coreRV64EvalScriptBase + off) :=
    ⟨old.1, old.2.1, fun eq => old.2.2 ((keep _ _ (h.statics _ member)).symm.trans eq)⟩
  have main := Protected.ofText write env.warm.exec image env.text
  have helper := Protected.ofText write env.warm.guardEx h.helper env.helper
  have key : Protected live sp low (r 15) guard 8 :=
    ⟨h.key.mono h.subset, gap, env.value.2.2⟩
  refine ⟨?_, env.text, env.helper, env.statics,
    ⟨env.ptr.1, (keep _ _ h.cell).trans env.ptr.2.1, env.ptr.2.2⟩,
    ⟨env.value.1, (keep _ _ key).trans env.value.2.1, env.value.2.2⟩, env.status⟩
  exact ⟨main.mapped keep env.warm.text, env.warm.exec, env.warm.safe,
    helper.mapped keep env.warm.guard, env.warm.guardEx, env.warm.guardSafe,
    init (by decide) env.warm.zero, init (by decide) env.warm.one,
    init (by decide) env.warm.no, init (by decide) env.warm.yes⟩

/-- The linked interpreter retains its initialized guards, canary
and permissions across the allocation and setup calls. -/
theorem Legacy.environment (h : Legacy p live remaining m bias sp low guard r)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k) :
    Environment p heap (bias + coreRV64EvalScriptBase) sp (r 15) guard canary :=
  h.restore num.number.write num.reserved.image num.number.key.2.2.2.1 env keep

/-- The length alone is read to evaluate an empty script. -/
theorem EmptyScript.protectedSize (h : EmptyScript p m sp err a)
    (same : readLE heap (a + 28) 4 = readLE m (a + 28) 4) : EmptyScript p heap sp err a := by
  refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, h.2⟩
  rw [same]
  exact h.1.2.2

/-- The verifier prefix through the two template calls is still
executable and outside both frames and the optional status. -/
theorem Loaded.verdictText (loaded : Loaded p m bias sp err fn) :
    Text.Mapped (bias + coreRV64VerifyScriptBase) verdictCode m ∧
    TextAccess p (bias + coreRV64VerifyScriptBase) verdictCode.size ∧
    Outside sp err (bias + coreRV64VerifyScriptBase) verdictCode.size := by
  have fits : 0 + 1116 ≤ coreRV64VerifyScript.size := by decide +kernel
  have text := region_mapped loaded.1 0 1116
  have fetch := region_span loaded.2.1.2 fits
  have outside := loaded.2.2.1.field 0 1116 fits
  rw [BitVec.add_zero] at text fetch outside
  refine ⟨text, ⟨loaded.2.1.1, fetch⟩, ?_⟩
  rw [verdictCode, region_size fits]
  exact outside

/-- The linked verifier and sized delete remain loaded at the
decision point with the original caller registers and guard. -/
theorem Legacy.decision (h : Legacy p live remaining m bias sp low guard r)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (saved : Saved heap sp canary r)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k) :
    TemplateText p heap (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode ∧
    DisjointRead sp 128 (bias + coreRV64VerifyScriptBase) verdictCode.size ∧
    Span remaining (bias + coreRV64VerifyScriptBase) verdictCode.size ∧
    Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r heap := by
  have fits : 0 + 1116 ≤ coreRV64VerifyScript.size := by decide +kernel
  have reserve := region_span h.verifier fits
  rw [BitVec.add_zero] at reserve
  obtain ⟨mapped, ex, safe⟩ := loaded.verdictText
  have span := Protected.ofText num.number.write ex (reserve.mono h.subset) safe
  have code : TemplateText p heap (templateLow sp) (bias + coreRV64VerifyScriptBase)
      verdictCode := ⟨span.mapped keep mapped, ex, safe.templates⟩
  have rel := h.release
  rw [← releaseLocation] at rel
  have delete := Protected.ofText num.number.write rel.2.1 (rel.2.2.2.mono h.subset) rel.2.2.1
  have key : Protected live sp low (r 15) guard 8 :=
    ⟨h.key.mono h.subset, num.number.key.2.2.2.1, env.value.2.2⟩
  exact ⟨code, safe.clear, reserve, returnPrefix code reserve,
    ⟨delete.mapped keep rel.1, rel.2.1, rel.2.2.2⟩,
    ⟨frames.1, h.frame⟩, frames.2.2.1, ⟨stack, link⟩, saved,
    env.value.1, h.key, (keep _ _ key).trans env.value.2.1⟩

end BtcLean.Impl.ISA.RV64.Verify
