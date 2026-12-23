import BtcLean.Impl.ISA.RV64.VerifySuffixFrame
import BtcLean.Impl.ISA.RV64.EvalSuffix

/-!
  # Releasing the stack after a failed RV64 unlocking script

  The first interpreter failure skips the saved stack and enters
  the main destructor at offset 424. The occupied slots and total
  allocation can have different lengths.

  Checked claims:
  * The verifier deletes the published payloads and releases the
    full array before restoring the original caller.
  * Its false result and the interpreter status survive cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.TruncatedSuffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live remaining : Word → Prop}
  {base bias fn sp guard canary verdict array low : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {m : Memory} {items : Items}

/-- A nonempty stack at the main destructor releases all payloads
and its actual allocation while preserving the saved verdict. -/
theorem finishMain
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 424) (state : Leaving r sp guard verdict s.regs)
    (view : MainStack p live s.mem sp array capacity items)
    (runtime : StackReleases p live response base sp array capacity items s) :
    ∃ back, StackDeleted p live response base sp array capacity items s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨nonempty, fits, stack, slots, owned, data⟩ := view
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * items.length ≤ 24 * capacity := by omega
  have pending : Pending p (withRegion live array (24 * capacity)) s.mem array items :=
    ⟨owned.extended slots, data, by have := slots.2.2.1; omega, by omega,
      by simpa using slots.1.2.1.field 0 _ bound,
      by simpa using (regionSpan live fit.le).field 0 _ bound⟩
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact pending.finish env ⟨stack.1, cap⟩ (restrictFresh slots (fun _ hx => .inl hx))
    (pending.firstFrom env (.inr pc) state stack pending.access.2.2) runtime

/-- The checked branch reaches the main stack destructor and returns
through the verifier link after every release. -/
def ThroughMain (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) (items : Items)
    (s : State) (post : State → Prop) : Prop :=
  ∃ start back, CheckedTrace p s start ∧ start.pc = base + 424 ∧
    StackDeleted p live response base sp array capacity items start back ∧ Returns p back post

/-- The unlocking failure preserves status 15, skips the locking
script and returns zero after the last sized delete. -/
theorem finishFailed
    (h : Zero p live remaining m bias sp guard canary r)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s)
    (intact : Intact r sp canary m s.mem) (space : child sp = low + 144)
    (key : DisjointRead low 144 guard 8)
    (post : Eval.Payload.Suffix.Failed p live s.regs (child sp) array capacity items s.mem t)
    (nonempty : items ≠ [])
    (mapped : ∀ {a image}, Text.Mapped a image s.mem → TextAccess p a image.size →
      Span live a image.size → Text.Mapped a image t.mem)
    (runtime : ∀ start, StackReleases p remaining response
      (bias + coreRV64VerifyScriptBase) sp array capacity items start) :
    ThroughMain p remaining response (bias + coreRV64VerifyScriptBase) sp array capacity items t
      (Returned r remaining m sp low false 15) := by
  obtain ⟨ret, restore, no, status, fits, header, ⟨entries, owned, slots⟩, effects⟩ := post
  rw [call.2.2.1] at header
  have view : MainStack p live t.mem sp array capacity items :=
    ⟨nonempty, fits, header, slots, owned, entries⟩
  have below {a : Word} {k : Nat} (gap : DisjointRead low 144 a k) :
      DisjointRead (child sp + -112) 112 a k := by
    rw [Eval.Numeric.readerBase space]
    exact gap.storeField 32 112 (by decide)
  obtain ⟨keep, _, saved⟩ := intact
  have cur := env.after keep
  have restored := frameAfterUnlock cur call (h.frame.1.mono h.subset) effects
    (below (scratchApart space)) saved
  have guardWord := readAfterUnlock call effects (h.key.mono h.subset) (below key) cur.value.2.2
  obtain ⟨text, _⟩ := loaded.templates keep
  obtain ⟨truth, test, reserve⟩ := truthPrefix text (h.verifier.mono h.subset)
  obtain ⟨code, exec, span⟩ := returnPrefix text h.verifier
  have release := h.release
  rw [← releaseLocation] at release
  have image := keep.mapped release.2.2.1 release.1
  let base := bias + coreRV64VerifyScriptBase
  have cleanup : Cleanup p remaining base sp guard canary r t.mem :=
    ⟨⟨mapped code exec (span.mono h.subset), exec, span⟩,
      ⟨mapped image release.2.1 (release.2.2.2.mono h.subset), release.2.1, release.2.2.2⟩,
      ⟨frames.1, h.frame.1⟩, frames.2.2.1, ⟨stack, link⟩, restored,
      cur.value.1, h.key, guardWord.trans cur.value.2.1⟩
  have ready : CheckedArrives p t (fun u =>
      u.pc = base + 424 ∧ Leaving r sp guard 0 u.regs ∧ u.mem = t.mem) := by
    have text := mapped truth test reserve
    obtain ⟨_, site, _, _, _, _, _, _, _, _, args⟩ := call
    obtain ⟨pc, regs, heap⟩ := t
    dsimp only at ret restore no text
    rw [site] at ret
    subst pc
    obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restore
    have current : Live r sp guard regs := by
      simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
    exact failedUnlock text current no test
  obtain ⟨start, path, dest, state, same⟩ := ready
  have item := view.restrict h.subset
  rw [← same] at item cleanup
  obtain ⟨back, freed, last, out, trace, ret, step, pc, abi, result, kept⟩ :=
    finishMain cleanup dest state item (runtime start)
  rw [same] at kept
  refine ⟨start, back, path, dest, freed, last, out, trace, ret, step, pc, abi, result, ?_, ?_⟩
  · intro nz
    rw [call.2.2.2.2.2.2.2.2.1] at status
    rw [kept.read (h.frame.2 nz)]
    exact status nz
  intro a k safe
  have prior := readAfterUnlock call effects (safe.1.mono h.subset) (below safe.2.1) safe.2.2
  exact (kept.read safe.1).trans (prior.trans (keep _ _ safe.2.2))

end BtcLean.Impl.ISA.RV64.Verify.TruncatedSuffix
