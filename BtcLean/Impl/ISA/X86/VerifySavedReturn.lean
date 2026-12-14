import BtcLean.Impl.ISA.X86.VerifySavedPublish

/-!
  # Returning from the x86-64 verifier with both stacks allocated

  The copy is destroyed before the original. Each destructor
  releases one byte and a 24-byte element. The linked return
  restores the caller's stack and nonvolatile registers.

  Checked claims:
  * The four deletes use the actual allocation pointers and sizes.
  * The Boolean and status selected by the earlier template checks
    reach the caller, and other protected reads retain their values.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word}
  {base sp fs canary ret buf src dst ptr : Word} {n : Nat}
  {live remaining : Word → Prop} {response : State → Option State} {s y : State}
  {enabled ok : Bool}

/-- The runtime releases the two saved allocations before answering
the two reached requests for the original stack. -/
def FourReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src dst ptr : Word) (y : State) : Prop :=
  ∀ start, CheckedTrace p y start → start.pc = base + 645 →
    SavedReleases p live response base sp buf src dst ptr start ∧
    ∀ mid back t,
      ViaDelete p (vectorLive live buf src dst) response base sp 692 ptr 1 start mid →
      ViaDelete p (sourceLive live buf src) response base sp 725 dst 24 mid back →
      CheckedTrace p back t → t.pc = base + 750 →
      Releases p live response base sp src buf 1 t

/-- The common link is readable. The four reached requests free
the copied byte, copied header, original byte and original header
in order, with the caller's return last. -/
def ThroughSaved (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src dst ptr : Word) (y : State) (post : State → Prop) : Prop :=
  UserSpan p.readable (sp + 1864#64) 8 ∧
    ∃ start mid back t main last,
      CheckedTrace p y start ∧ start.pc = base + 645 ∧
      ViaDelete p (vectorLive live buf src dst) response base sp 692 ptr 1 start mid ∧
      ViaDelete p (sourceLive live buf src) response base sp 725 dst 24 mid back ∧
      CheckedTrace p back t ∧ t.pc = base + 750 ∧
      ViaDelete p (withElement live src) response base sp 798 buf 1 t main ∧
      ViaDelete p live response base sp 836 src 24 main last ∧ Returns p last post

/-- Status publication, the saved stack destructor and the main
stack destructor return the selected Boolean after all four deletes,
preserving the original caller's nonvolatile registers and live reads. -/
theorem returnSavedNumber
    (text : TemplateText p s.mem sp base verdictCode)
    (env : Cleanup p remaining base sp fs canary ret r s.mem)
    (slot : Status p sp (r 9)) (status : r 9 ≠ 0 → Span remaining (r 9) 4)
    (frame : Span live sp 2640) (sub : ∀ x, remaining x → live x)
    (alloc : SavedStorage p live buf src dst ptr)
    (items : SavedNumber sp buf src dst ptr n s.mem)
    (path : CheckedTrace p s y)
    (decision : Chosen base sp fs (r 9) src (src + 24) (cleared s.mem sp enabled) ok y)
    (runtime : FourReleases p remaining response base sp buf src dst ptr y) :
    ThroughSaved p remaining response base sp buf src dst ptr y
      (Decided r remaining s.mem sp fs ret (finalCode ok) ok) := by
  obtain ⟨_, start, routed, entry, thread, leave, vector, stop, size, route⟩ :=
    publishSavedNumber text env.access env.write slot items decision
  obtain ⟨saved, main⟩ := runtime start routed entry
  subst fs
  have now := env.routed (path.trans routed) route slot
  have active := fun h => (status h).mono sub
  obtain ⟨byte, item, vec, fresh⟩ := alloc
  have orig := savedOutside frame active (fun _ h => .inl h) item
  have copy := savedOutside frame active (fun _ h => .inl (.inl h)) vec
  obtain ⟨value, cap⟩ := route.savedItem copy items
  obtain ⟨mid, back, t, freed, release, jump, site, tls, args, next, same⟩ :=
    releaseSaved now entry leave vector stop size vec.1.2.1 copy.1 value fresh.1.1 cap
      vec.1.1 saved
  have header := items.2.2.1.1
  have old : OneItem p s.mem sp src buf 1 :=
    ⟨item.1.1, item.1.2.1, singleLimit items.1, header.1, header.2.2⟩
  obtain ⟨nz, read, limit, pointer, endPtr⟩ :=
    same.mainItem env.frame item orig.1 (route.one slot old orig)
  obtain ⟨first, last, payload, drop, before, out, trace, tail, step, pc, seg, restore, result,
      kept⟩ :=
    finishOne next site args nz read limit pointer endPtr (main mid back t freed release jump site)
  rw [Payload, ite_eq_right byte.1.1] at payload
  refine ⟨Spend.xSlot env.access (by decide), start, mid, back, t, first, last, routed, entry,
    freed, release, jump, site, payload, drop, before, out, trace, tail, step, pc, seg.trans tls,
    restore, result, ?_, ?_⟩
  · intro present
    have gap := (slot present).2.flip.storeField 1864 104 (by decide)
    rw [kept _ _ (status present) gap, same _ _ (sourceSpan (status present)) gap]
    exact route.status slot present
  · intro a k span outside
    have gap := outside.1.storeField 1864 104 (by decide)
    exact (kept a k span gap).trans
      ((same a k (sourceSpan span) gap).trans (route.preserved a k outside))

end BtcLean.Impl.ISA.X86.Verify
