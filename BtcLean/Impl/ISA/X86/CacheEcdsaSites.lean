import BtcLean.Impl.ISA.Core.CacheKey
import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.HasherCall
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of x86-64 ComputeEntryECDSA

  SignatureCache::ComputeEntryECDSA hashes the signature hash, the key and the
  signature after the salt of the cache.

  Checked claims:
  * The prologue saves the registers and the stack guard, copies the salted
    context and passes the signature hash to Write.
  * The first byte of the key gives the length for the second Write.
  * The third Write receives the bytes of the signature.
  * The entry is passed to Finalize.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CacheEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (Announces)
open Hasher
open scoped CoreTap SchnorrHash
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of ComputeEntryECDSA. -/
abbrev here : Word := coreAMD64ComputeEntryECDSABase

/-- ComputeEntryECDSA with its 136-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64ComputeEntryECDSA
  size := 4240

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64ComputeEntryECDSA m ∧
    UserSpan p.executable here coreAMD64ComputeEntryECDSA.size

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(104, guard), (112, g 3), (120, g 5), (128, g 12)]

/-- The live registers after the prologue. RBX holds the vector, RBP the key
and R12 the place for the entry. -/
def live (g : Nat → Word) : Nat → Word
  | 3 => g 1
  | 5 => g 8
  | 12 => g 6
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs guard place : Word}

/-- The prologue and the copy of the salted context. -/
theorem enter (text : Text p m) (room : StackRoom p 4104 136 8 sp) (top : r 4 = sp + 136#64)
    (guarded : Foreign routine p sp (fs + 40#64) 8) (source : Foreign routine p sp place 104)
    (arg : r 7 = place) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t =>
      t.pc = here + 115#64 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = live r j) ∧
      t.regs 7 = sp ∧ t.regs 6 = r 2 ∧ t.regs 2 = 32#64 ∧
      Changes (spots sp [(0, 136)]) m t.mem ∧
      Slots t.mem sp (saved r (readLE m (fs + 40#64) 8)) ∧
      ∀ k < 13, readLE t.mem (sp + BitVec.ofNat 64 (8 * k)) 8 =
        readLE m (place + BitVec.ofNat 64 (8 * k)) 8) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have away := guarded.apart
  have area : Foreign routine p sp (place + BitVec.ofNat 64 0) 104 := by simpa using source
  have first := Hasher.Foreign.apart (source.head 8 (by decide))
  have start : UserSpan p.readable place 16 := (source.head 16 (by decide)).1
  tap_steps 11 code ex room area [top, StackReads.foreign away, StackReads.foreign first, arg,
    put_apply, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff] 115
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [calleeSaved, live, put_apply]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top]
  · intro k lt
    interval_cases k <;> x86_norm [Nat.reduceMul]

variable {rs : List (Word × Nat)} {t : State} {dst back : Word}

/-- The signature hash is passed to Write. -/
theorem hashSite {hash : Word} (h : Point routine sp fs m rs g 115#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 7 = sp + 0#64) (src : t.regs 6 = hash)
    (len : t.regs 2 = 32#64) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 120#64 u ∧
      u.regs 6 = hash ∧ u.regs 2 = 32#64) := by
  tap_open h env t here coreAMD64ComputeEntryECDSA as r f mem top kept df change code ex
  replace ctx : r 7 = sp + 0#64 := ctx
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, src, len⟩

/-- The length of the key follows from its first byte. The key is passed to
Write. -/
theorem keySite {key size : Word} {tag : UInt8} (h : Point routine sp fs m rs g 120#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 0 = sp + 0#64) (at_ : g 5 = key)
    (read : UserSpan p.readable key 1)
    (first : readLE t.mem key 1 = tag.toBitVec.zeroExtend 64) (shape : Announces tag size) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 157#64 u ∧
      u.regs 6 = key ∧ u.regs 2 = size) := by
  tap_open h env t here coreAMD64ComputeEntryECDSA as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  replace first : readLE mem key 1 = tag.toBitVec.zeroExtend 64 := first
  have r5 : r 5 = key := (kept 5 (by decide)).trans at_
  x86_block code
  simp only [r5]
  refine ⟨by simpa using read, ?_⟩
  rcases shape with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩
  all_goals
    x86_norm [first]
    simp (config := { decide := true }) only [↓reduceIte]
    iterate 6
      try x86_block code 149
      try simp (config := { decide := true }) only [BitVec.reduceAdd, BitVec.reduceOfInt]
    rw [top]
    exact ⟨env.push, by dsimp only; decide, _, .refl,
      ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, r5, rfl⟩

/-- The signature is passed to Write. -/
theorem sigSite {vec data len : Word} (h : Point routine sp fs m rs g 157#64 t)
    (env : Env routine p sp t.mem) (ctx : t.regs 0 = sp + 0#64) (at_ : g 3 = vec)
    (read : UserSpan p.readable vec 16) (first : readLE t.mem vec 8 = data)
    (last : readLE t.mem (vec + 8#64) 8 = data + len) :
    CheckedArrives p t (fun u => Call routine .write sp fs g t.mem (sp + 0#64) 175#64 u ∧
      u.regs 6 = data ∧ u.regs 2 = len) := by
  tap_open h env t here coreAMD64ComputeEntryECDSA as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  replace first : readLE mem vec 8 = data := first
  replace last : readLE mem (vec + 8#64) 8 = data + len := last
  have r3 : r 3 = vec := (kept 3 (by decide)).trans at_
  have size : data + (len + -data) = len := by
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm, BitVec.sub_add_cancel]
  x86_block code
  simp only [r3]
  x86_norm [top, first, last]
  rw [size, ← Eval.WitnessHash.link_eq]
  exact ⟨by simpa using read.field 0 8 (by decide), read.field 8 8 (by decide), env.push,
    by dsimp only; decide, _, .refl, ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp),
      by x86_kept kept with []⟩, rfl, rfl⟩

/-- The entry is passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 175#64 t) (env : Env routine p sp t.mem)
    (ctx : t.regs 0 = sp + 0#64) (to_ : g 12 = dst) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g t.mem (sp + 0#64) 186#64 u ∧
      u.regs 6 = dst) := by
  tap_open h env t here coreAMD64ComputeEntryECDSA as r f mem top kept df change code ex
  replace ctx : r 0 = sp + 0#64 := ctx
  have r12 : r 12 = dst := (kept 12 (by decide)).trans to_
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, ctx.trans (BitVec.add_zero sp), by x86_kept kept with []⟩, r12⟩

/-- With the guard intact the routine returns to the caller. -/
theorem finish (h : Point routine sp fs m rs g 186#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4104 136 8 sp) (held : Slots t.mem sp (saved r guard))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (link : readLE t.mem (sp + 136#64) 8 = back) (user : back.toNat < 2 ^ 47)
    (rest : ∀ j ∈ calleeSaved, j ∉ [3, 5, 12] → g j = r j) :
    CheckedArrives p t (fun u => CallSite (sp + 144#64) fs r back u ∧ u.mem = t.mem) := by
  tap_open h env t here coreAMD64ComputeEntryECDSA as q f mem top kept df change code ex
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s104, s112, s120, s128, -⟩ := held
  x86_steps 1 code ex room [top, s104, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s112, s120, s128, link]
  have old (j : Nat) (mem : j ∈ calleeSaved) (no : j ∉ [3, 5, 12]) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, user, rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩
  exact ⟨rfl, rfl, rfl, old 13 (by decide) (by decide), old 14 (by decide) (by decide),
    old 15 (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.CacheEcdsa
