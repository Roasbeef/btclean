import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeTapTweakHash

  Checked claims:
  * The prologue saves the registers and the stack guard and copies the
    global context to the frame.
  * The key and the root are passed to Write, the cleared result to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapTweak

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher
open scoped CoreTap SchnorrHash
open Eval.WitnessHash (cleared)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeTapTweakHash. -/
abbrev here : Word := coreAMD64ComputeTapTweakHashBase

/-- ComputeTapTweakHash with its 248-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeTapTweakHash
  size := 4352

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeTapTweakHash m ∧
    UserSpan p.executable here coreAMD64ComputeTapTweakHash.size

/-- The global context for the TapTweak tag. -/
abbrev tagged : Word := coreAMD64HasherTapTweak

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(216, guard), (224, g 3), (232, g 5), (240, g 12)]

/-- The live registers after the prologue. RBX holds the result pointer, RBP
the root and R12 the context. -/
def live (g : Nat → Word) (sp : Word) : Nat → Word
  | 3 => g 7
  | 5 => g 2
  | 12 => sp + 112#64
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags} {sp fs guard : Word}

/-- The prologue, the test of the root and the copy of the global context. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 248 8 sp) (top : r 4 = sp + 248#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8) (source : Foreign routine p sp tagged 104)
    (root : r 2 ≠ 0) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => t.pc = here + 170#64 ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = live r sp j) ∧ t.fsBase = fs ∧ t.regs 7 = sp + 112#64 ∧
      t.regs 6 = r 6 ∧ t.regs 2 = 32#64 ∧ Changes (spots sp [(0, 248)]) m t.mem ∧
      Slots t.mem sp (saved r (readLE m (fs + 40#64) 8)) ∧
      ∀ k < 13, readLE t.mem (sp + 112#64 + BitVec.ofNat 64 (8 * k)) 8 =
        readLE m (tagged + BitVec.ofNat 64 (8 * k)) 8) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  have some : (r 2 == 0#64) = false := by simpa using root
  have area : Foreign routine p sp (here + BitVec.ofNat 64 8033808) 104 := source
  tap_steps 12 code ex room area [top, StackReads.foreign away, some, Bool.false_eq_true,
    ↓reduceIte] 170
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [calleeSaved, live, put_apply]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]
  · intro k lt
    interval_cases k <;> x86_norm [Nat.reduceMul] <;> rfl

variable {rs : List (Word × Nat)} {t : State} {key root dst back : Word}

/-- The key is passed to Write. -/
theorem keySite (h : Point routine sp fs m rs g 170#64 t) (env : Env routine p sp t.mem)
    (a7 : t.regs 7 = sp + 112#64) (a6 : t.regs 6 = key) (a2 : t.regs 2 = 32#64) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 112#64) 175#64 u ∧
      u.regs 6 = key ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeTapTweakHash as r f mem top kept df change code ex
  replace a7 : r 7 = sp + 112#64 := a7
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, a7, by x86_kept kept with []⟩, a6, a2⟩

/-- The merkle root is passed to Write. -/
theorem rootSite (h : Point routine sp fs m rs g 175#64 t) (env : Env routine p sp t.mem)
    (ctx : g 12 = sp + 112#64) (from_ : g 5 = root) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 112#64) 191#64 u ∧
      u.regs 6 = root ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeTapTweakHash as r f mem top kept df change code ex
  have r12 : r 12 = sp + 112#64 := (kept 12 (by decide)).trans ctx
  have r5 : r 5 = root := (kept 5 (by decide)).trans from_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, r12, by x86_kept kept with []⟩, r5, rfl⟩

/-- The result is cleared and passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 191#64 t) (env : Env routine p sp t.mem)
    (ctx : g 12 = sp + 112#64) (to_ : g 3 = dst)
    (own : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g (cleared t.mem dst)
      (sp + 112#64) 213#64 u ∧ u.regs 6 = dst) := by
  tap_open h env t here coreAMD64ComputeTapTweakHash as r f mem top kept df change code ex
  have r12 : r 12 = sp + 112#64 := (kept 12 (by decide)).trans ctx
  have r3 : r 3 = dst := (kept 3 (by decide)).trans to_
  have low : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have high : UserSpan p.writable (dst + 16#64) 16 := own.field 16 16 (by decide)
  x86_steps 2 code ex code [r3]
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, r12, by x86_kept kept with []⟩, rfl⟩

/-- With the guard intact the routine returns the result pointer to the
caller. -/
theorem finish (h : Point routine sp fs m rs g 213#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4104 248 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 248#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (to_ : g 3 = dst) (rest : g 13 = r 13 ∧ g 14 = r 14 ∧ g 15 = r 15) :
    CheckedArrives p t (fun u => CallSite (sp + 256#64) fs r back u ∧ u.mem = t.mem ∧
      u.regs 0 = dst) := by
  tap_open h env t here coreAMD64ComputeTapTweakHash as q f mem top kept df change code ex
  have r3 : q 3 = dst := (kept 3 (by decide)).trans to_
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s216, s224, s232, s240, -⟩ := held
  x86_steps 1 code ex room [top, s216, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s224, s232, s240, link]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    user, ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, r3⟩
  exact ⟨rfl, rfl, rfl, (kept 13 (by decide)).trans rest.1, (kept 14 (by decide)).trans rest.2.1,
    (kept 15 (by decide)).trans rest.2.2⟩

end BtcLean.Impl.ISA.X86.CoreTapTweak
