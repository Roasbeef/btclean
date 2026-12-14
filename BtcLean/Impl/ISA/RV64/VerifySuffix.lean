import BtcLean.Impl.ISA.RV64.VerifyLocking
import BtcLean.Impl.ISA.RV64.VerifyTemplateEntry

/-!
  # Inputs to the RV64 verifier suffix at the original entry

  A call to the second interpreter must recover its saved caller
  state from the prefix. The loader supplies the template and delete
  symbols. The original witness and the actual flag bits determine
  which checked continuations can run.

  Checked claims:
  * Both template predicates still read the original script length.
  * The chosen witness, guard and error slot have the required layout.
  * The prefix supplies the remaining saved registers and stack copy.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {s : State} {r : Nat → Word}
  {bias sp low guard fn canary data stop a err : Word} {n : Nat}
  {live remaining : Word → Prop} {op : UInt8} {flags : BtcLean.Script.Flags}
  {witness : List (List UInt8)}

/-- The witness argument or the address of the static empty witness. -/
def selected (bias : Word) (r : Nat → Word) :=
  selectedWitness (bias + coreRV64VerifyScriptBase) (r 12)

/-- The original symbol mapping survives both stacks and the optional
error field. It remains live across the specified allocation calls. -/
def LoadedText (p : Permissions) (live : Word → Prop) (m : Memory) (sp err a : Word)
    (image : Array (BitVec 8)) : Prop :=
  Text.Mapped a image m ∧ TextAccess p a image.size ∧ Outside sp err a image.size ∧
    Span live a image.size

/-- Caller-visible permissions and values for the verifier suffix.
The stack saves and the P2SH spill are established by execution. -/
structure Suffix (p : Permissions) (live remaining : Word → Prop) (m : Memory)
    (bias sp low guard : Word) (r : Nat → Word) (flags : BtcLean.Script.Flags)
    (witness : List (List UInt8)) : Prop where
  /-- Releases preserve the still-live subset of allocation-time storage. -/
  subset : ∀ a, remaining a → live a
  /-- All needed verifier instructions stay live until return. -/
  verifier : Span remaining (bias + coreRV64VerifyScriptBase) verdictCode.size
  /-- The P2SH predicate is mapped at the same load bias. -/
  p2sh : LoadedText p live m sp (r 15) (bias + coreRV64IsPayToScriptHashBase)
    coreRV64IsPayToScriptHash
  /-- The witness predicate is mapped at the same load bias. -/
  program : LoadedText p live m sp (r 15) (bias + coreRV64IsWitnessProgramBase)
    coreRV64IsWitnessProgram
  /-- The delete entry remains live through the last release. -/
  release : LoadedText p remaining m sp (r 15) (bias + coreRV64SizedDeleteBase)
    coreRV64SizedDelete
  /-- The guard pointer is protected during allocation. -/
  cell : Protected live sp low (r 15) (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8
  /-- The prevector size is protected during allocation. -/
  length : Protected live sp low (r 15) (r 11 + 28) 4
  /-- A null witness argument requires an empty witness. -/
  omitted : r 12 = 0 → witness = []
  /-- Only witness emptiness is observed on this path. -/
  vector : flags.witness → Protected live sp low (r 15) (selected bias r) 16 ∧
    WitnessView p m (selected bias r) witness.isEmpty
  /-- The original guard remains live through the last release. -/
  key : Span remaining guard 8 ∧ DisjointRead low 144 guard 8
  /-- The caller protects its frame and any error word through both releases. -/
  frame : Span remaining sp 720 ∧ (r 15 ≠ 0 → Span remaining (r 15) 4)
  /-- The stack workspace of the two predicates is unavailable for allocation. -/
  slots : Span live (templateLow sp) 120
  /-- The actual witness enforcement bit agrees with the selected flags. -/
  flag : r 13 &&& 2048 = if flags.witness then 2048 else 0
  /-- The actual P2SH bit agrees with the selected flags. -/
  bit : r 13 &&& 1 = if flags.p2sh then 1 else 0
  /-- Enabling the witness rule also enables P2SH. -/
  valid : flags.witness → flags.p2sh
  /-- The CLEANSTACK policy flag is disabled. -/
  off : r 13 &&& 256 = 0

/-- The verifier's local initialization writes are within its frame. -/
theorem Outside.clear (h : Outside sp err a n) : DisjointRead sp 128 a n :=
  fun i hi => le_trans (by decide : 128 ≤ 720) (h.1 i hi)

/-- A symbol outside all verifier outputs remains available after the prefix. -/
theorem LoadedText.after {image : Array (BitVec 8)} (loaded : LoadedText p live m sp err a image)
    (keep : Preserved sp err m heap) : TemplateText p heap (templateLow sp) a image :=
  ⟨keep.mapped loaded.2.2.1 loaded.1, loaded.2.1, loaded.2.2.1.templates⟩

/-- The checked prefix preserves the witness vector cursors. -/
theorem WitnessView.preserved {empty : Bool} (view : WitnessView p m a empty)
    (keep : Preserved sp err m heap) (safe : Outside sp err a 16) :
    WitnessView p heap a empty := by
  have head : Outside sp err a 8 := by simpa using safe.field 0 8 (by decide)
  refine ⟨view.1, view.2.1, ?_⟩
  erw [keep _ _ head, keep _ _ (safe.field 8 8 (by decide))]
  exact view.2.2

/-- The readable size field and a failed template match suffice to
prepare both linked checks after the verifier prefix. -/
theorem Suffix.testsOfSize {extra : Word → Nat → Prop}
    (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : DataAccess p.readable (r 11 + 28) 4)
    (keep : Preserved sp (r 15) m heap)
    (input : Nonmatching p heap (r 11) (Slots (templateLow sp) sp extra)) :
    TemplateEnv p heap (bias + coreRV64VerifyScriptBase) sp (templateLow sp)
        guard (selected bias r) r flags.witness witness.isEmpty extra ∧
      Reserved live (bias + coreRV64VerifyScriptBase) sp low (selected bias r) r flags.witness ∧
      ClearSafe (bias + coreRV64VerifyScriptBase) sp (selected bias r) r flags.witness := by
  have first := h.p2sh
  have second := h.program
  obtain ⟨p2sh, program, _⟩ := shapeLocations bias
  rw [← p2sh] at first
  rw [← program] at second
  obtain ⟨text, clear⟩ := loaded.templates keep
  have cell := (env.after keep).ptr
  have protect := h.cell
  rw [← same_cell] at cell protect
  have size := h.length
  have pointer := h.vector
  refine ⟨⟨text, first.after keep, second.after keep, templateTop sp, frames.templates.1,
    ⟨frames.1, frames.2.1⟩, frames.templates.2,
    ⟨cell.1, cell.2.2.templates, cell.2.1⟩,
    ⟨env.value.1, env.value.2.2.templates⟩,
    ⟨pk, size.2.2.templates, input⟩, ?_⟩,
    ⟨h.verifier.mono h.subset, first.2.2.2, second.2.2.2, protect, size,
      fun on => (pointer on).1⟩,
    clear, size.2.2.clear, cell.2.2.clear, fun on => (pointer on).1.2.2.clear⟩
  intro on
  have safe := (pointer on).1.2.2
  exact ⟨safe.templates, (pointer on).2.preserved keep safe⟩

/-- Both template checks see the represented inputs preserved by
the verifier prefix along with the loaded symbols and witness view. -/
theorem Suffix.testsFor {bytes : List UInt8} {extra : Word → Nat → Prop}
    (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop bytes)
    (keep : Preserved sp (r 15) m heap)
    (input : Nonmatching p heap (r 11) (Slots (templateLow sp) sp extra)) :
    TemplateEnv p heap (bias + coreRV64VerifyScriptBase) sp (templateLow sp)
        guard (selected bias r) r flags.witness witness.isEmpty extra ∧
      Reserved live (bias + coreRV64VerifyScriptBase) sp low (selected bias r) r flags.witness ∧
      ClearSafe (bias + coreRV64VerifyScriptBase) sp (selected bias r) r flags.witness := by
  exact h.testsOfSize loaded frames env pk.size keep input

/-- The selected coin's represented byte yields a short script in
both layouts. All other template inputs follow from the original
symbol maps and the prefix's memory preservation. -/
theorem Suffix.tests (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [op])
    (keep : Preserved sp (r 15) m heap) :
    TemplateEnv p heap (bias + coreRV64VerifyScriptBase) sp (templateLow sp)
        guard (selected bias r) r flags.witness witness.isEmpty ∧
      Reserved live (bias + coreRV64VerifyScriptBase) sp low (selected bias r) r flags.witness ∧
      ClearSafe (bias + coreRV64VerifyScriptBase) sp (selected bias r) r flags.witness := by
  exact h.testsFor loaded frames env pk keep
    (.inl (shortSize (pk.after env keep).storage (by simp)))

/-- The continuation needs the empty P2SH backup and the saved
caller, independently of the main stack contents. -/
theorem Suffix.continuationWithStack {bytes : List UInt8}
    (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop bytes)
    (input : Nonmatching p m (r 11) (Slots (templateLow sp) sp (Protected live sp low (r 15))))
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (ptr : s.regs 18 = selected bias r) (bit : readLE s.mem (sp + 8) 8 = r 13 &&& 1)
    (keep : Preserved sp (r 15) m s.mem)
    (backup : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r) :
    Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r flags.witness witness.isEmpty flags.p2sh s := by
  have same := keep _ _ h.length.2.2
  have current := input.after same (fun _ _ h => h)
    (fun _ _ h i k fit => keep _ _ (h.2.2.2.2.field i k fit))
  obtain ⟨tests, reserve, clear⟩ := h.testsFor loaded frames env pk keep current
  have release := h.release
  rw [← releaseLocation] at release
  have cur := env.after keep
  refine ⟨h.subset, tests, reserve, clear, cur, ?_, h.key.2, h.slots,
    backup, ptr, h.flag, bit.trans h.bit, h.valid, h.off, h.frame.2⟩
  exact ⟨returnPrefix tests.code h.verifier,
    ⟨keep.mapped release.2.2.1 release.1, release.2.1, release.2.2.2⟩,
    ⟨frames.1, h.frame.1⟩, frames.2.2.1, ⟨stack, link⟩, saved,
    cur.value.1, h.key.1, cur.value.2.1⟩

/-- The saved verifier registers and empty copy after the first call
supply the rest of the continuation. In particular the P2SH bit was
stored by the verifier itself. -/
theorem Suffix.continuationFor {bytes : List UInt8}
    (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop bytes)
    (input : Nonmatching p m (r 11) (Slots (templateLow sp) sp (Protected live sp low (r 15))))
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (ptr : s.regs 18 = selected bias r) (bit : readLE s.mem (sp + 8) 8 = r 13 &&& 1)
    (intact : Intact r sp canary m s.mem) :
    Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r flags.witness witness.isEmpty flags.p2sh s :=
  h.continuationWithStack loaded frames env pk input stack link ptr bit intact.1
    intact.2.1.2.2.2 intact.2.2

/-- A single locking opcode needs only the original length check
to establish the verifier continuation. -/
theorem Suffix.continuation (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [op])
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (ptr : s.regs 18 = selected bias r) (bit : readLE s.mem (sp + 8) 8 = r 13 &&& 1)
    (intact : Intact r sp canary m s.mem) :
    Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r flags.witness witness.isEmpty flags.p2sh s := by
  exact h.continuationFor loaded frames env pk (.inl (shortSize pk.storage (by simp)))
    stack link ptr bit intact

end BtcLean.Impl.ISA.RV64.Verify
