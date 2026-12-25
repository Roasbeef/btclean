import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeTapbranchHash

  Checked claims:
  * The prologue saves the registers and the stack guard and copies the
    global context to the frame.
  * Both children are passed to memcmp. The sign of its result selects the
    order in which they are passed to Write.
  * The cleared result is passed to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapBranch

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open Hasher
open scoped CoreTap SchnorrHash
open Eval.WitnessHash (cleared)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeTapbranchHash. -/
abbrev here : Word := coreAMD64ComputeTapbranchHashBase

/-- ComputeTapbranchHash with its 168-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeTapbranchHash
  size := 4272

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeTapbranchHash m ∧
    UserSpan p.executable here coreAMD64ComputeTapbranchHash.size

/-- The global context for the TapBranch tag. -/
abbrev tagged : Word := coreAMD64HasherTapBranch

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(104, guard), (120, g 3), (128, g 5), (136, g 12), (144, g 13), (152, g 14), (160, g 15)]

/-- The live registers up to the comparison. RBX holds the result pointer,
R13 and R14 the children, RBP and R12 their lengths. -/
def early (g : Nat → Word) : Nat → Word
  | 3 => g 7
  | 5 => g 2
  | 12 => g 8
  | 13 => g 6
  | 14 => g 1
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags} {sp fs guard : Word}

/-- The prologue, the copy of the global context and the call of memcmp for
two children of 32 bytes. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 168 8 sp) (top : r 4 = sp + 168#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8) (source : Foreign routine p sp tagged 104)
    (left : r 2 = 32#64) (right : r 8 = 32#64) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (early r) heap coreAMD64MemcmpPLTBase (here + 164#64) t ∧ t.regs 7 = r 6 ∧
      t.regs 6 = r 1 ∧ t.regs 2 = 32#64 ∧ Changes (spots sp [(0, 168)]) m heap ∧
      Slots heap sp (saved r (readLE m (fs + 40#64) 8)) ∧
      ∀ k < 13, readLE heap (sp + BitVec.ofNat 64 (8 * k)) 8 =
        readLE m (tagged + BitVec.ofNat 64 (8 * k)) 8) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  have least : (decide ((32#64).toNat < (32#64).toNat) || 32#64 == 32#64) = true := by decide
  have some : (32#64 == 0#64) = false := by decide
  have area : Foreign routine p sp (here + BitVec.ofNat 64 8025488) 104 := source
  tap_steps 15 code ex room area [top, StackReads.foreign away, left, right, least, some,
    Bool.false_eq_true, ↓reduceIte, true_and, put_apply, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceEqDiff] 159
  x86_block code
  x86_norm [top]
  refine ⟨by stack_access room, by dsimp only; decide, _, .refl, _, ⟨?_, rfl,
    by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]
    rfl
  · simp [calleeSaved, early, put_apply, left, right]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]
  · intro k lt
    interval_cases k <;> x86_norm [Nat.reduceMul] <;> rfl

variable {rs : List (Word × Nat)} {t : State} {dst back : Word}

/-- The sign of the comparison selects the first child for Write. -/
theorem orderSite (h : Point routine sp fs m rs g 164#64 t) (env : Env routine p sp t.mem)
    (one : g 5 = 32#64) (two : g 12 = 32#64) :
    CheckedArrives p t (fun u =>
      if ((t.regs 0).truncate 32).toInt < 0 then
        Call routine .write sp fs (put g 15 sp) t.mem (sp + 0#64) 286#64 u ∧ u.regs 6 = g 13 ∧
          u.regs 2 = 32#64
      else Call routine .write sp fs (put g 15 sp) t.mem (sp + 0#64) 200#64 u ∧
          u.regs 6 = g 14 ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeTapbranchHash as r f mem top kept df change code ex
  have r5 : r 5 = 32#64 := (kept 5 (by decide)).trans one
  have r12 : r 12 = 32#64 := (kept 12 (by decide)).trans two
  have r13 : r 13 = g 13 := kept 13 (by decide)
  have r14 : r 14 = g 14 := kept 14 (by decide)
  x86_block code
  generalize low : (r 0).truncate 32 = x
  by_cases zero : x = 0#32
  · have hit : (!BitVec.zeroExtend 64 x == (0 : Word)) = false := by rw [zero]; decide
    simp only [hit, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    have equal : BitVec.toInt (r 5 - r 12) = 0 := by rw [r5, r12]; decide
    have same : ¬x.toInt < 0 := by rw [zero]; decide
    x86_block code
    simp only [equal, same, Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.reduceAdd]
    x86_block code
    rw [top]
    exact ⟨env.push, by dsimp only; decide, _, .refl,
      ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept kept with [top]⟩, r14, r12⟩
  · have hit : (!BitVec.zeroExtend 64 x == (0 : Word)) = true := by bv_decide
    simp only [hit, ↓reduceIte]
    x86_block code
    simp only [low, BitVec.reduceOfInt, BitVec.reduceAdd]
    x86_block code
    have sign : (BitVec.signExtend 64 x).toInt = x.toInt :=
      BitVec.toInt_signExtend_of_le (by decide)
    simp only [sign, decide_eq_true_eq, BitVec.reduceOfInt, BitVec.reduceAdd]
    by_cases less : x.toInt < 0
    · simp only [less, ↓reduceIte]
      x86_block code
      rw [top]
      exact ⟨env.push, by dsimp only; decide, _, .refl,
        ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept kept with [top]⟩, r13, r5⟩
    · simp only [less, ↓reduceIte]
      x86_block code
      rw [top]
      exact ⟨env.push, by dsimp only; decide, _, .refl,
        ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept kept with [top]⟩, r14, r12⟩

/-- The second child is passed to Write in either order. -/
theorem secondSite (less : Bool)
    (h : Point routine sp fs m rs g (if less then 286#64 else 200#64) t)
    (env : Env routine p sp t.mem) (ctx : g 15 = sp) (one : g 5 = 32#64) (two : g 12 = 32#64) :
    CheckedArrives p t (fun u =>
      Call routine .write sp fs g t.mem (sp + 0#64) (if less then 300#64 else 214#64) u ∧
        u.regs 6 = (if less then g 14 else g 13) ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeTapbranchHash as r f mem top kept df change code ex
  have r15 : r 15 = sp := (kept 15 (by decide)).trans ctx
  have r5 : r 5 = 32#64 := (kept 5 (by decide)).trans one
  have r12 : r 12 = 32#64 := (kept 12 (by decide)).trans two
  have r13 : r 13 = g 13 := kept 13 (by decide)
  have r14 : r 14 = g 14 := kept 14 (by decide)
  cases less
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    x86_block code
    rw [top]
  · exact ⟨env.push, by dsimp only; decide, _, .refl,
      ⟨rfl, rfl, rfl, rfl, r15, by x86_kept kept with []⟩, r13, r5⟩
  · exact ⟨env.push, by dsimp only; decide, _, .refl,
      ⟨rfl, rfl, rfl, rfl, r15, by x86_kept kept with []⟩, r14, r12⟩

/-- Both orders continue at the same block. -/
theorem jumpSite (h : Point routine sp fs m rs g 300#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 214#64 u ∧ u.mem = t.mem) := by
  tap_open h env t here coreAMD64ComputeTapbranchHash as r f mem top kept df change code ex
  x86_block code 214
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl⟩

/-- The result is cleared and passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 214#64 t) (env : Env routine p sp t.mem)
    (ctx : g 15 = sp) (to_ : g 3 = dst) (own : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g (cleared t.mem dst)
      (sp + 0#64) 236#64 u ∧ u.regs 6 = dst) := by
  tap_open h env t here coreAMD64ComputeTapbranchHash as r f mem top kept df change code ex
  have r15 : r 15 = sp := (kept 15 (by decide)).trans ctx
  have r3 : r 3 = dst := (kept 3 (by decide)).trans to_
  have low : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have high : UserSpan p.writable (dst + 16#64) 16 := own.field 16 16 (by decide)
  x86_steps 2 code ex code [r3]
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, r15, by x86_kept kept with []⟩, rfl⟩

/-- With the guard intact the routine returns the result pointer to the
caller. -/
theorem finish (h : Point routine sp fs m rs g 236#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4104 168 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 168#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (to_ : g 3 = dst) :
    CheckedArrives p t (fun u => CallSite (sp + 176#64) fs r back u ∧ u.mem = t.mem ∧
      u.regs 0 = dst) := by
  tap_open h env t here coreAMD64ComputeTapbranchHash as q f mem top kept df change code ex
  have r3 : q 3 = dst := (kept 3 (by decide)).trans to_
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s104, s120, s128, s136, s144, s152, s160, -⟩ := held
  x86_steps 1 code ex room [top, s104, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s120, s128, s136, s144, s152, s160,
    link]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user,
    ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, r3⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CoreTapBranch
