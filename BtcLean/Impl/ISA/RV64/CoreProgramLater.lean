import BtcLean.Impl.ISA.RV64.CoreLaterCode
import BtcLean.Impl.ISA.RV64.CoreProgramStart

/-!
  # Programs without a rule in VerifyWitnessProgram on RV64

  Anyone can spend an output whose witness program has a version without a
  rule. The witness may be anything.

  Checked claims:
  * `programLater`: the function returns success for every version above 0,
    except for a version 1 program of 32 bytes outside P2SH. This holds with
    the flag for upgradable witness programs off, and the status word keeps its
    value.
  * `programInactive`: without the TAPROOT flag the function returns success
    for that program too.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k version : Nat} {rows : List StackRow} {wrapped : Bool}
  {u : State} {post : State → Prop}

/-- The variables that the exit needs. -/
private theorem kept_cells : ∀ v ∈ C.cells, v ∈ C.entered := fun _ mem => List.mem_cons_of_mem _ mem

/-- Every callee keeps the registers of every path. -/
private theorem groundOwn : ∀ v ∈ C.ground src, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) :=
  fun v mem => mainOwn (n := 0) v (List.mem_append_left _ mem)

/-- IsPayToAnchor runs, and the function returns with success. -/
private theorem laterAnchor (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.ground src) (programEntry + 636) u) (off : C.flags &&& 4096#64 = 0)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.entered [])
    (next : ∀ v status, ProgramDone p H S base start C mine k 1 status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have seen := world.seen h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have input := world.program.now trail
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, link, regs, object, same⟩ := laterCall linked hold
  obtain ⟨pcT, g, m'⟩ := t
  dsimp only at *
  subst pc same
  refine .code path ?_
  obtain ⟨w, path, back, answer, keep⟩ := anchorTest linked fixed.room (groundRegs regs).1 link
    (by decide) seen object input.read input.even
    (input.clear _ List.mem_cons_self).reads input.first input.last
    (by have := input.small; omega) input.readData
  refine .code path ?_
  have h1 := h.store (rs := []) (os := [(18446744073709551592#64, 24)]) fixed keep (by simp)
    (by decide) (by
      simp only [ProgramCall.entered, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) entered_clear.fits
  have linked := world.linked.work fixed.ses h1.work
  have regsW := returnRegs regs back groundOwn
  obtain ⟨pcW, g', m''⟩ := w
  obtain ⟨pc, -, -⟩ := back
  dsimp only at *
  subst pc
  obtain ⟨y, path, pc, regs, same⟩ := laterAnswer linked fixed.room regsW
    (entered_empty h1.cells) off answer
  exact .code path (programExit world ⟨pc, regs⟩ (same.symm ▸ h1.forget kept_cells) rfl
    fun v => next v _)

/-- For a program without a rule the function returns success. -/
theorem programLater (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u (word version)) (some : version ≠ 0)
    (few : version < 2 ^ 32) (nested : u.regs 16 = nestedArg wrapped)
    (free : ¬(version = 1 ∧ C.hash.length = 32 ∧ wrapped = false))
    (off : C.flags &&& 4096#64 = 0)
    (next : ∀ v status, ProgramDone p H S base u.mem C mine k 1 status v →
      Served p lib post v) : Served p lib post u := by
  have nonzero : word version ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some this
  refine programOther world cover input entry nonzero fun v site full h => ?_
  rw [nested] at site
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have object := world.program.now trail
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨w, path, same, rest⟩ := laterRoute linked fixed.room regs full few free object.read
    object.even object.first object.last (by have := object.small; omega) (entered_empty h.cells)
    off
  refine .code path ?_
  rw [← same] at h
  cases wrapped
  · exact laterAnchor world ⟨rest.1, rest.2.1⟩ off h next
  · exact programExit world ⟨rest.1, rest.2⟩ (h.forget kept_cells) rfl fun v => next v _

/-- Without the TAPROOT flag a version 1 program of 32 bytes has no rule
either. The function clears the status. -/
theorem programInactive (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u 1) (nested : u.regs 16 = 0)
    (size : C.hash.length = 32) (off : C.flags &&& 131072#64 = 0)
    (next : ∀ v, ProgramDone p H S base u.mem C mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  refine programOther world cover input entry (by decide) fun v site full h => ?_
  rw [nested] at site
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have object := world.program.now trail
  have last := object.last
  rw [size] at last
  generalize u.mem = start at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨w, path, pc, regs, same⟩ := taprootOff linked regs full object.read object.even
    object.first last off world.errSome world.stored
  exact .code path (programSet world ⟨pc, regs⟩ same (by decide) (h.forget kept_cells) next)

end BtcLean.Impl.ISA.RV64.CoreWitness
