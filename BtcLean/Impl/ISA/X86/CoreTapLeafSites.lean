import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeTapleafHash

  Checked claims:
  * The prologue saves the registers and the stack guard and copies the
    global context to the frame.
  * The leaf version and the script are passed to Write, the length to
    WriteCompactSize and the cleared result to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapLeaf

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher
open scoped CoreTap SchnorrHash
open Eval.WitnessHash (cleared)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeTapleafHash. -/
abbrev here : Word := coreAMD64ComputeTapleafHashBase

/-- ComputeTapleafHash with its 168-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeTapleafHash
  size := 4272

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeTapleafHash m ∧
    UserSpan p.executable here coreAMD64ComputeTapleafHash.size

/-- The global context for the TapLeaf tag. -/
abbrev tagged : Word := coreAMD64HasherTapLeaf

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(120, guard), (136, g 3), (144, g 5), (152, g 12), (160, g 13)]

/-- The live registers after the prologue. RBX holds the result pointer, RBP
the context, R12 the length and R13 the script. -/
def live (g : Nat → Word) (sp : Word) : Nat → Word
  | 3 => g 7
  | 5 => sp + 16#64
  | 12 => g 1
  | 13 => g 2
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags} {sp fs guard : Word}

/-- The prologue stores the leaf version in the frame and copies the global
context. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 168 8 sp) (top : r 4 = sp + 168#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8) (source : Foreign routine p sp tagged 104) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => t.pc = here + 155#64 ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = live r sp j) ∧ t.fsBase = fs ∧ t.regs 7 = sp + 16#64 ∧
      t.regs 6 = sp + 15#64 ∧ t.regs 2 = 1#64 ∧ Changes (spots sp [(0, 168)]) m t.mem ∧
      Slots t.mem sp (saved r (readLE m (fs + 40#64) 8)) ∧
      readLE t.mem (sp + 15#64) 1 = ((r 6).truncate 8).zeroExtend 64 ∧
      ∀ k < 13, readLE t.mem (sp + 16#64 + BitVec.ofNat 64 (8 * k)) 8 =
        readLE m (tagged + BitVec.ofNat 64 (8 * k)) 8) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  have area : Foreign routine p sp (here + BitVec.ofNat 64 7996912) 104 := source
  tap_steps 13 code ex room area [top, StackReads.foreign away] 155
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [calleeSaved, live, put_apply]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]
  · x86_norm [top]
  · intro k lt
    interval_cases k <;> x86_norm [Nat.reduceMul] <;> rfl

variable {rs : List (Word × Nat)} {t : State} {len script dst back : Word}

/-- The leaf version in the frame is passed to Write. -/
theorem versionSite (h : Point routine sp fs m rs g 155#64 t) (env : Env routine p sp t.mem)
    (a7 : t.regs 7 = sp + 16#64) (a6 : t.regs 6 = sp + 15#64) (a2 : t.regs 2 = 1#64) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 16#64) 160#64 u ∧
      u.regs 6 = sp + 15#64 ∧ u.regs 2 = 1#64) := by
  tap_open h env t here coreAMD64ComputeTapleafHash as r f mem top kept df change code ex
  replace a7 : r 7 = sp + 16#64 := a7
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, a7, by x86_kept kept with []⟩, a6, a2⟩

/-- The length of the script is passed to WriteCompactSize. -/
theorem countSite (h : Point routine sp fs m rs g 160#64 t) (env : Env routine p sp t.mem)
    (ctx : g 5 = sp + 16#64) (from_ : g 12 = len) :
    CheckedArrives p t (fun u => Call routine .count sp fs g t.mem (sp + 16#64) 171#64 u ∧
      u.regs 6 = len) := by
  tap_open h env t here coreAMD64ComputeTapleafHash as r f mem top kept df change code ex
  have r5 : r 5 = sp + 16#64 := (kept 5 (by decide)).trans ctx
  have r12 : r 12 = len := (kept 12 (by decide)).trans from_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, rfl, rfl, r5, by x86_kept kept with []⟩, r12⟩

/-- The script is passed to Write. -/
theorem scriptSite (h : Point routine sp fs m rs g 171#64 t) (env : Env routine p sp t.mem)
    (ctx : g 5 = sp + 16#64) (from_ : g 12 = len) (at_ : g 13 = script) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 16#64) 185#64 u ∧
      u.regs 6 = script ∧ u.regs 2 = len) := by
  tap_open h env t here coreAMD64ComputeTapleafHash as r f mem top kept df change code ex
  have r5 : r 5 = sp + 16#64 := (kept 5 (by decide)).trans ctx
  have r12 : r 12 = len := (kept 12 (by decide)).trans from_
  have r13 : r 13 = script := (kept 13 (by decide)).trans at_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, r5, by x86_kept kept with []⟩, r13, r12⟩

/-- The result is cleared and passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 185#64 t) (env : Env routine p sp t.mem)
    (ctx : g 5 = sp + 16#64) (to_ : g 3 = dst)
    (own : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g (cleared t.mem dst)
      (sp + 16#64) 207#64 u ∧ u.regs 6 = dst) := by
  tap_open h env t here coreAMD64ComputeTapleafHash as r f mem top kept df change code ex
  have r5 : r 5 = sp + 16#64 := (kept 5 (by decide)).trans ctx
  have r3 : r 3 = dst := (kept 3 (by decide)).trans to_
  have low : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have high : UserSpan p.writable (dst + 16#64) 16 := own.field 16 16 (by decide)
  x86_steps 2 code ex code [r3]
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, r5, by x86_kept kept with []⟩, rfl⟩

/-- With the guard intact the routine returns the result pointer to the
caller. -/
theorem finish (h : Point routine sp fs m rs g 207#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4104 168 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 168#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (to_ : g 3 = dst) (rest : g 14 = r 14 ∧ g 15 = r 15) :
    CheckedArrives p t (fun u => CallSite (sp + 176#64) fs r back u ∧ u.mem = t.mem ∧
      u.regs 0 = dst) := by
  tap_open h env t here coreAMD64ComputeTapleafHash as q f mem top kept df change code ex
  have r3 : q 3 = dst := (kept 3 (by decide)).trans to_
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s120, s136, s144, s152, s160, -⟩ := held
  x86_steps 1 code ex room [top, s120, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s136, s144, s152, s160, link]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, user, ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, r3⟩
  exact ⟨rfl, rfl, rfl, rfl, (kept 14 (by decide)).trans rest.1,
    (kept 15 (by decide)).trans rest.2⟩

end BtcLean.Impl.ISA.X86.CoreTapLeaf
