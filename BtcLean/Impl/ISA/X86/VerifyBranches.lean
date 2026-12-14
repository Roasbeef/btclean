import BtcLean.Impl.ISA.X86.VerifyDecision
import BtcLean.Impl.ISA.X86.VerifyTemplateReady

/-!
  # Template miss decisions after the x86-64 Boolean test

  A true stack item reaches one of three paths. The verifier can
  bypass both calls, test P2SH alone or test witness and then P2SH.
  The combined proof starts with a live script and a saved flags word.

  Checked claims:
  * The saved P2SH and witness bits select the reached template calls.
  * After template misses with CLEANSTACK off, a nonempty unexpected
    witness selects the error branch. Other cases select success.
  * The final decision preserves the main stack bounds, saved caller
    fields and null program vector.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs err pk first last ptr : Word} {enabled empty p2sh : Bool}

/-- The inputs in caller slots and the witness vector used by the
template checks after a true stack item. -/
structure TemplateInputs (p : Permissions) (m : Memory) (sp pk ptr first last : Word)
    (p2sh enabled empty : Bool) : Prop where
  /-- The locking script is available for both template checks. -/
  script : readLE m (sp + 1928#64) 8 = pk
  /-- The verifier saved the low P2SH bit during the first return. -/
  slot : (readLE m (sp + 1896#64) 4).truncate 32 = if p2sh then 1 else 0
  /-- The saved flags specify whether to check the witness. -/
  mask : (readLE m (sp + 1960#64) 4).truncate 32 &&& 2048 = witnessMask enabled
  /-- This path excludes the policy check for a clean stack. -/
  clean : (readLE m (sp + 1960#64) 4).truncate 32 &&& 256 = 0
  /-- The first stack pointer is in the main vector. -/
  start : readLE m (sp + 1984#64) 8 = first
  /-- The end pointer is in the next word. -/
  stop : readLE m (sp + 1992#64) 8 = last
  /-- The verifier saved the selected witness pointer. -/
  witness : readLE m (sp + 1952#64) 8 = ptr
  /-- An enabled witness check may inspect both vector cursors. -/
  view : enabled = true → WitnessView p m ptr empty
  /-- The witness header lies outside the call frames when needed. -/
  away : enabled = true → DisjointRead sp 2632 ptr 16

private theorem transfer (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (frame : Framed m heap sp 2632)
    (same : ∀ (off : Word) (j : Nat), 1896 ≤ off.toNat → off.toNat + j ≤ 2048 →
      (off.toNat + j ≤ 1904 ∨ 1908 ≤ off.toNat) →
      readLE heap (sp + off) j = readLE m (sp + off) j) :
    TemplateInputs p heap sp pk ptr first last p2sh enabled empty := by
  refine ⟨(same _ _ (by decide) (by decide) (by decide)).trans h.script, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide) (by decide)).trans h.start,
    (same _ _ (by decide) (by decide) (by decide)).trans h.stop,
    (same _ _ (by decide) (by decide) (by decide)).trans h.witness, ?_, h.away⟩
  · rw [same _ _ (by decide) (by decide) (by decide), h.slot]
  · rw [same _ _ (by decide) (by decide) (by decide), h.mask]
  · rw [same _ _ (by decide) (by decide) (by decide), h.clean]
  · exact fun on => (h.view on).after (fun i hi => frame _ _ ((h.away on).field i 8 hi))

/-- The cleared program and saved mask are inside the verifier's writable frame. -/
theorem cleared_frame (m : Memory) (sp : Word) (enabled : Bool) :
    Framed m (cleared m sp enabled) sp 2632 := by
  unfold cleared
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The original verifier fields survive initialization of the program vector. -/
theorem TemplateInputs.cleared (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty) :
    TemplateInputs p (Verify.cleared m sp enabled) sp pk ptr first last p2sh enabled empty := by
  apply transfer h (cleared_frame m sp enabled)
  intro off j lo hi maskGap
  apply cleared_read
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The template inputs remain available after either short helper call. -/
theorem TemplateInputs.after (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (frame : TemplateFrame m heap sp) :
    TemplateInputs p heap sp pk ptr first last p2sh enabled empty :=
  transfer h frame.whole (fun off j lo hi _ => frame.slot off j lo (by omega))

/-- Outside the helper scratch space the decision preserves the
supplied memory. Both stack cursors have been reloaded. -/
def Chosen (base sp fs err first last : Word) (m : Memory) (ok : Bool) (t : State) : Prop :=
  ∃ out, TemplateFrame m out sp ∧ Decision base sp fs err first last out ok t

/-- A checked P2SH miss leads to the status branch selected by the
saved witness mask and the emptiness of the witness. -/
theorem chooseP2SHMiss (env : TemplateReady p m base sp fs pk)
    (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (args : TemplateArgs sp err r)
    (mask : (readLE m (sp + 1904#64) 4).truncate 32 = witnessMask enabled)
    (miss : readLE m (sp + 1880#64) 1 = 0) :
    CheckedArrives p ⟨base + 1465, r, f, m, fs⟩
      (Chosen base sp fs err first last m (!enabled || empty)) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, live, no, zero, frame⟩ :=
    env.p2sh (f := f) (fun _ _ _ => rfl) args h.script miss
  dsimp only at dest thread live no zero frame
  subst pc seg
  have now := env.after frame.whole
  have kept := h.after frame
  have flag : (readLE mem (sp + 1904#64) 4).truncate 32 = witnessMask enabled := by
    rw [frame.slot _ _ (by decide) (by decide), mask]
  obtain ⟨_, t, path, done⟩ :=
    afterP2SH (f := fl) (fs := fs) now.text.1 now.read live no kept.clean kept.start kept.stop
      flag zero kept.witness kept.view now.text.2.1
  exact ⟨valid, t, start.trans path, mem, frame, done⟩

private theorem fromMiss {s : State}
    (env : TemplateReady p m base sp fs pk)
    (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (mask : (readLE m (sp + 1904#64) 4).truncate 32 = witnessMask enabled)
    (entry : CheckedArrives p s (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame m t.mem sp)) :
    CheckedArrives p s (Chosen base sp fs err first last m (!enabled || empty)) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, live, zero, frame⟩ := entry
  dsimp only at dest thread live zero frame
  subst pc seg
  have flag : (readLE mem (sp + 1904#64) 4).truncate 32 = witnessMask enabled := by
    rw [frame.slot _ _ (by decide) (by decide), mask]
  obtain ⟨_, t, path, out, more, done⟩ :=
    chooseP2SHMiss (f := fl) (env.after frame.whole) (h.after frame) live flag zero
  exact ⟨valid, t, start.trans path, out, frame.trans more, done⟩

/-- The template checks on a script missing both templates select success
exactly when the witness is disabled or empty. The flags require P2SH
when witness verification is enabled and exclude CLEANSTACK. -/
theorem chooseMiss (env : TemplateReady p m base sp fs pk)
    (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (args : TemplateArgs sp err r) (validFlags : enabled = true → p2sh = true) :
    CheckedArrives p ⟨base + 950, r, f, m, fs⟩
      (Chosen base sp fs err first last (cleared m sp enabled) (!enabled || empty)) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, live, same, flags⟩ :=
    clearProgram (f := f) (fs := fs) env.text.1 env.text.2.2 env.read env.write env.aligned
      args rfl h.mask env.text.2.1
  dsimp only at dest thread live same flags
  subst seg mem
  have now := env.after (cleared_frame m sp enabled)
  have inputs := h.cleared
  have mask := (cleared_fields m sp enabled).2
  cases enabled
  · rw [ite_eq_right (by decide)] at dest
    subst pc
    obtain ⟨_, ⟨pc, regs, g, heap, seg⟩, next, dest, tls, same, keep, bits⟩ :=
      selectP2SH (fs := fs) (f := fl) now.text.1 now.read live inputs.slot now.text.2.1
    dsimp only at dest tls same keep bits
    subst seg heap
    cases p2sh
    · rw [ite_eq_right (by decide)] at dest
      subst pc
      have clean : (regs 0).truncate 32 &&& 256 = 0 := by rw [bits, flags, h.clean]
      obtain ⟨_, t, path, result⟩ :=
        plain (fs := fs) (f := g) now.text.1 now.read keep clean inputs.start inputs.stop
          now.text.2.1
      exact ⟨valid, t, start.trans (next.trans path), _, fun _ _ _ => rfl, result⟩
    · rw [ite_eq_left rfl] at dest
      subst pc
      have skip := noWitness (fs := fs) (f := g) now.text.1 now.write keep now.text.2.1
      obtain ⟨_, t, path, done⟩ := fromMiss now inputs mask skip
      exact ⟨valid, t, start.trans (next.trans path), done⟩
  · rw [ite_eq_left rfl] at dest
    subst pc
    have slot := inputs.slot
    rw [ite_eq_left (validFlags rfl)] at slot
    have miss := now.witness (f := fl) (fun _ _ _ => rfl) live inputs.script slot
    obtain ⟨_, t, path, done⟩ := fromMiss now inputs mask miss
    exact ⟨valid, t, start.trans path, done⟩

/-- The P2SH return reaches the status branch selected by the saved
witness mask and the emptiness of the witness. -/
theorem chooseP2SH (env : TemplateEnv p m base sp fs pk)
    (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (args : TemplateArgs sp err r)
    (mask : (readLE m (sp + 1904#64) 4).truncate 32 = witnessMask enabled)
    (miss : readLE m (sp + 1880#64) 1 = 0) :
    CheckedArrives p ⟨base + 1465, r, f, m, fs⟩
      (Chosen base sp fs err first last m (!enabled || empty)) :=
  chooseP2SHMiss env.ready h args mask miss

/-- The template checks on a short locking script select success
exactly when the witness is disabled or empty. The flags require P2SH
when witness verification is enabled and exclude CLEANSTACK. -/
theorem chooseShort (env : TemplateEnv p m base sp fs pk)
    (h : TemplateInputs p m sp pk ptr first last p2sh enabled empty)
    (args : TemplateArgs sp err r) (validFlags : enabled = true → p2sh = true) :
    CheckedArrives p ⟨base + 950, r, f, m, fs⟩
      (Chosen base sp fs err first last (cleared m sp enabled) (!enabled || empty)) :=
  chooseMiss env.ready h args validFlags

end BtcLean.Impl.ISA.X86.Verify
