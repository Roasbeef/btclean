import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.HasherCall
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeEntrySchnorr

  SignatureCache::ComputeEntrySchnorr hashes the signature hash, the key and the
  signature after the salt of the cache.

  Checked claims:
  * The prologue saves the registers and the stack guard, copies the salted
    context and passes the signature hash to Write.
  * The second Write receives the 32 bytes of the key.
  * The third Write receives the bytes of the signature.
  * The entry is passed to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CacheSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher
open scoped CoreTap SchnorrHash
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeEntrySchnorr. -/
abbrev here : Word := coreAMD64ComputeEntrySchnorrBase

/-- ComputeEntrySchnorr with its 152-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeEntrySchnorr
  size := 4256

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeEntrySchnorr m ∧
    UserSpan p.executable here coreAMD64ComputeEntrySchnorr.size

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(104, guard), (120, g 3), (128, g 5), (136, g 12), (144, g 13)]

/-- The live registers after the prologue. RBX holds the place for the
entry, RBP the start of the signature, R12 its length and R13 the key. -/
def live (g : Nat → Word) : Nat → Word
  | 3 => g 6
  | 5 => g 1
  | 12 => g 8
  | 13 => g 9
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs guard place : Word}

set_option maxHeartbeats 400000 in
-- The prologue holds thirteen loads between twelve stores, and each load skips them.
/-- The prologue and the copy of the salted context. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 152 8 sp) (top : r 4 = sp + 152#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8)
    (source : Foreign routine p sp (place + 104#64) 104) (arg : r 7 = place) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t =>
      t.pc = here + 136#64 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = live r j) ∧
      t.regs 7 = sp ∧ t.regs 6 = r 2 ∧ t.regs 2 = 32#64 ∧
      Changes (spots sp [(0, 152)]) m t.mem ∧
      Slots t.mem sp (saved r (readLE m (fs + 40#64) 8)) ∧
      ∀ k < 13, readLE t.mem (sp + BitVec.ofNat 64 (8 * k)) 8 =
        readLE m (place + 104#64 + BitVec.ofNat 64 (8 * k)) 8) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  have area : Foreign routine p sp (place + BitVec.ofNat 64 104) 104 := source
  tap_steps 12 code ex room area [top, StackReads.foreign away, arg, put_apply,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff] 136
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [calleeSaved, live, put_apply]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]
  · intro k lt
    interval_cases k <;> x86_norm [Nat.reduceMul]

variable {rs : List (Word × Nat)} {t : State} {dst back : Word}

/-- The signature hash is passed to Write. -/
theorem hashSite {hash : Word} (h : Point routine sp fs m rs g 136#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 7 = sp + 0#64) (src : t.regs 6 = hash)
    (len : t.regs 2 = 32#64) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 141#64 u ∧
      u.regs 6 = hash ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeEntrySchnorr as r f mem top kept df change code ex
  replace ctx : r 7 = sp + 0#64 := ctx
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, src, len⟩

/-- The key is passed to Write. -/
theorem keySite {key : Word} (h : Point routine sp fs m rs g 141#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 0 = sp + 0#64) (at_ : g 13 = key) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 157#64 u ∧
      u.regs 6 = key ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeEntrySchnorr as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  have r13 : r 13 = key := (kept 13 (by decide)).trans at_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, r13, rfl⟩

/-- The signature is passed to Write. -/
theorem sigSite {data len : Word} (h : Point routine sp fs m rs g 157#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 0 = sp + 0#64) (from_ : g 5 = data)
    (size : g 12 = len) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 171#64 u ∧
      u.regs 6 = data ∧ u.regs 2 = len) := by
  tap_open h env t here coreAMD64ComputeEntrySchnorr as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  have r5 : r 5 = data := (kept 5 (by decide)).trans from_
  have r12 : r 12 = len := (kept 12 (by decide)).trans size
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, r5, r12⟩

/-- The entry is passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 171#64 t) (env : Env routine p sp t.mem)
    (ctx : t.regs 0 = sp + 0#64) (to_ : g 3 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g t.mem (sp + 0#64) 182#64 u ∧
      u.regs 6 = dst) := by
  tap_open h env t here coreAMD64ComputeEntrySchnorr as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  have r3 : r 3 = dst := (kept 3 (by decide)).trans to_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, r3⟩

/-- With the guard intact the routine returns to the caller. -/
theorem finish (h : Point routine sp fs m rs g 182#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4104 152 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 152#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (rest : ∀ j ∈ calleeSaved, j ∉ [3, 5, 12, 13] → g j = r j) :
    CheckedArrives p t (fun u => CallSite (sp + 160#64) fs r back u ∧ u.mem = t.mem) := by
  tap_open h env t here coreAMD64ComputeEntrySchnorr as q f mem top kept df change code ex
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s104, s120, s128, s136, s144, -⟩ := held
  x86_steps 1 code ex room [top, s104, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s120, s128, s136, s144, link]
  have old (j : Nat) (mem : j ∈ calleeSaved) (no : j ∉ [3, 5, 12, 13]) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, user, rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩
  exact ⟨rfl, rfl, rfl, rfl, old 14 (by decide) (by decide), old 15 (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.CacheSchnorr
