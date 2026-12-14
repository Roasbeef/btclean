import BtcLean.Impl.ISA.X86.VerifyOutcome

/-!
  # Returning from the true stack branch on x86-64

  After both templates miss, the saved flags and witness
  cursors determine whether the verifier reports success or an
  unexpected witness. The backup vector stays empty through both
  calls and the main vector contains one item with an optional payload.

  Checked claims:
  * The template scratch area and the new program leave the saved
    capacity and the empty backup intact.
  * The checked path from a true top item returns the legacy verdict
    and optional error code after the required releases.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {base sp fs canary ret buf cap fresh err code pk ptr : Word} {enabled empty p2sh : Bool}
  {live : Word → Prop} {response : State → Option State} {s : State}

/-- The backup of the initial empty vector has no allocation. -/
def Backup (m : Memory) (sp : Word) : Prop :=
  readLE m (sp + 2016#64) 8 = 0 ∧ readLE m (sp + 2024#64) 8 = 0 ∧
  readLE m (sp + 2032#64) 8 = 0

/-- The template calls leave the saved vector and the main
capacity word intact. -/
theorem TemplateFrame.slots (frame : TemplateFrame (cleared m sp enabled) heap sp)
    (off : Word) (lo : 2000 ≤ off.toNat) (hi : off.toNat + 8 ≤ 2048) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  rw [frame.slot _ _ (by omega) (by omega)]
  apply cleared_read
  all_goals
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The template calls preserve the empty backup and the program's null pointer. -/
theorem Backup.after (h : Backup m sp) (frame : TemplateFrame (cleared m sp enabled) heap sp) :
    EmptyCopy heap sp := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨(frame.slots _ (by decide) (by decide)).trans a,
    (frame.slots _ (by decide) (by decide)).trans b,
    (frame.slots _ (by decide) (by decide)).trans c,
    (frame.slot _ _ (by decide) (by decide)).trans (cleared_fields m sp enabled).1⟩

/-- Template calls and a status report followed by the three
backup spills satisfy the common destructor's frame contract. -/
theorem TemplateFrame.routedBy {out : Memory}
    (frame : TemplateFrame (cleared m sp enabled) heap sp)
    (spill : Framed (report heap err code) out (sp + 1912#64) 48) :
    Routed m out sp err code := by
  refine ⟨heap, ?_, frame.slots _ (by decide) (by decide), ?_⟩
  · have zero : Framed m (cleared m sp enabled) sp 2568 := by
      unfold cleared
      iterate 4
        apply Framed.write
        · decide
      exact fun _ _ _ => rfl
    exact fun a n gap =>
      (frame _ _ (gap.storeField 1792 104 (by decide))).trans (zero a n gap)
  · exact fun a n gap => spill a n (gap.storeField 1912 48 (by decide))

/-- The template checks and status writes fit the two groups of spills
allowed by the common destructor proof. -/
theorem TemplateFrame.routed (frame : TemplateFrame (cleared m sp enabled) heap sp)
    (err code : Word) : Routed m (released (report heap err code) sp) sp err code :=
  frame.routedBy (released_frame _ _)

/-- A checked path through the template misses returns the chosen
verdict and status after releasing the singleton stack. -/
theorem finishMiss (text : TemplateText p m sp base verdictCode)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (checks : ∀ {rs f}, TemplateArgs sp (r 9) rs →
      CheckedArrives p ⟨base + 950, rs, f, m, fs⟩
        (Chosen base sp fs (r 9) fresh (fresh + 24) (cleared m sp enabled) (!enabled || empty)))
    (choice : TopChoice base sp fs (r 9) fresh (fresh + 24) m true s)
    (cleanup : Cleanup p live base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (item : OneItem p m sp fresh buf cap) (away : Outside sp (r 9) fresh 24)
    (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s
      (Decided r live m sp fs ret (finalCode (!enabled || empty)) (!enabled || empty)) := by
  obtain ⟨pc, regs, f, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, _, _, yes⟩ := choice
  dsimp only at loc same thread args yes
  subst pc mem tls
  obtain ⟨_, mid, checks, heap, frame, chosen⟩ :=
    checks (f := f) ⟨args, yes⟩
  have text := (text.after (cleared_frame m sp enabled)).after frame.whole
  obtain ⟨_, start, final, entry, tls, leave, ready⟩ :=
    publish text.1 read write slot (copy.after frame) chosen text.2.1
  have path := checks.trans final
  refine returnDecision cleanup slot keep item away path entry tls leave ?_
    (runtime start path entry)
  rw [ready]
  exact frame.routed _ _

/-- A true item on the main stack accepts a short script unless the
enabled witness check sees a nonempty witness. Both outcomes reach
RET with the corresponding optional status and restored caller. -/
theorem finishShort (env : TemplateEnv p m base sp fs pk)
    (inputs : TemplateInputs p m sp pk ptr fresh (fresh + 24) p2sh enabled empty)
    (validFlags : enabled = true → p2sh = true)
    (choice : TopChoice base sp fs (r 9) fresh (fresh + 24) m true s)
    (cleanup : Cleanup p live base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (item : OneItem p m sp fresh buf cap) (away : Outside sp (r 9) fresh 24)
    (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s
      (Decided r live m sp fs ret (finalCode (!enabled || empty)) (!enabled || empty)) := by
  apply finishMiss env.text env.read env.write _ choice cleanup slot keep item away copy runtime
  exact fun args => chooseShort env inputs args validFlags

end BtcLean.Impl.ISA.X86.Verify
