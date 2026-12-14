import BtcLean.Impl.ISA.RV64.VerifySavedDestroy

/-!
  # Releasing the saved RV64 stack

  Checked claims:
  * Sized delete receives the saved payload and then its vector.
  * The second response enters the main destructor with the same
    verdict and preserves the bytes in the supplied source set.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf fresh dst ptr : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- Each reached delete call at its actual link has a response.
The first release protects the saved vector as well as all the
bytes needed by the original stack. -/
def SavedReleases (p : Permissions) (source : Word → Prop) (response : State → Option State)
    (base sp dst ptr : Word) (s : State) : Prop :=
  (∀ call, Request p base sp 402 ptr 1 s call →
    ∃ back, response call = some back ∧ GetOp.Resumes (withElement source dst) call back) ∧
  ∀ mid, ViaDelete p (withElement source dst) response base sp 402 ptr 1 s mid →
    mid.pc = base + 402 → ∀ call, Request p base sp 424 dst 24 mid call →
      ∃ back, response call = some back ∧ GetOp.Resumes source call back

/-- The saved vector cursors and byte capacity occupy callee-saved
registers during the first delete. -/
theorem Cursors.resumed (state : Cursors r sp guard verdict dst (dst + 24) 24 s.regs)
    (back : GetOp.Resumes live s t) :
    Cursors r sp guard verdict dst (dst + 24) 24 t.regs :=
  ⟨Leaving.resumed state.1 back, (back.2.1 23 (by decide)).trans state.2.1,
    (back.2.1 22 (by decide)).trans state.2.2.1, (back.2.1 27 (by decide)).trans state.2.2.2⟩

/-- The checked requests pass the saved byte and then its vector
to sized delete. The two responses preserve the supplied source
set and the verdict through the return to offset 424. -/
theorem releaseSaved {source : Word → Prop}
    (env : Cleanup p live base sp guard canary r s.mem)
    (includeLive : ∀ a, live a → source a)
    (entry : s.pc = base + 380) (state : Cursors r sp guard verdict dst (dst + 24) 24 s.regs)
    (read : Span p.readable dst 24) (aligned : dst.toNat % 8 = 0)
    (value : readLE s.mem dst 8 = ptr) (limit : readLE s.mem (dst + 16) 8 = ptr + 1)
    (nz : ptr ≠ 0) (allocated : dst ≠ 0)
    (runtime : SavedReleases p source response base sp dst ptr s) :
    ∃ mid back, ViaDelete p (withElement source dst) response base sp 402 ptr 1 s mid ∧
      ViaDelete p source response base sp 424 dst 24 mid back ∧ back.pc = base + 424 ∧
      Leaving r sp guard verdict back.regs ∧ Tokenizer.Keeps source s.mem back.mem := by
  obtain ⟨pc, rs, mem⟩ := s
  dsimp only at entry env state value limit
  subst pc
  obtain ⟨call, first, args, intact, idx⟩ :=
    dropSavedPayload env.code.1 state read aligned value limit nz env.code.2.1
  have ask := env.request first args intact.1.1 nz
  obtain ⟨⟨site, cur, heap⟩, response₁, kept⟩ := runtime.1 call ask
  have dest := kept.1.trans args.2.1
  dsimp only at dest
  subst site
  have via : ViaDelete p (withElement source dst) response base sp 402 ptr 1
      ⟨base + 380, rs, mem⟩ ⟨base + 402, cur, heap⟩ := ⟨call, ask, response₁, kept⟩
  have same : Tokenizer.Keeps source mem heap :=
    fun a h => (kept.2.2 a (.inl h)).trans (congrFun args.2.2.2.2 a)
  have next := env.after (fun a h => same a (includeLive a h))
  obtain ⟨again, second, header, leaving⟩ :=
    dropSavedHeader next.code.1 (intact.resumed kept)
      ((kept.2.1 8 (by decide)).trans idx) allocated next.code.2.1
  have ask₂ := next.request second header leaving.1 allocated
  obtain ⟨back, response₂, final⟩ := runtime.2 _ via rfl again ask₂
  exact ⟨_, back, via, ⟨again, ask₂, response₂, final⟩, final.1.trans header.2.1,
    Leaving.resumed leaving final, fun a h =>
      (final.2.2 a h).trans ((congrFun header.2.2.2.2 a).trans (same a h))⟩

end BtcLean.Impl.ISA.RV64.Verify
