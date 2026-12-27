import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CacheVerifyRefers
import BtcLean.Impl.ISA.X86.CacheVerifyStack
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CoreTapSeed
import BtcLean.Impl.ISA.X86.HasherPoint
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The blocks of the caching Schnorr verifier on x86-64

  CachingTransactionSignatureChecker::VerifySchnorrSignature computes the
  entry of the signature and looks it up. It calls the function of the base class
  when the cache does not have the entry.

  Checked claims:
  * The prologue saves the registers and the stack guard and passes the
    arguments to ComputeEntrySchnorr.
  * The entry is passed to the lookup, which may mark it.
  * An entry in the cache is a valid signature. Otherwise the arguments are
    passed to the base class.
  * Without the permission to add entries, the verdict of the base class is
    returned. Otherwise the entry of a valid signature is added first.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher
open scoped CoreTap SchnorrHash
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreAMD64CachingVerifySchnorrSignatureBase

/-- The function with its 104-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64CachingVerifySchnorrSignature
  size := 4208

/-- The routine is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64CachingVerifySchnorrSignature m ∧
    UserSpan p.executable here coreAMD64CachingVerifySchnorrSignature.size

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(40, guard), (56, g 3), (64, g 5), (72, g 12), (80, g 13), (88, g 14), (96, g 15), (104, back)]

/-- The live registers after the prologue. RBX holds the checker, R12 the
signature, RBP its length, R15 the key, R13 the hash and R14 the address of the
entry. -/
def live (g : Nat → Word) (sp : Word) : Nat → Word
  | 3 => g 7
  | 5 => g 2
  | 12 => g 6
  | 13 => g 8
  | 14 => sp
  | 15 => g 1
  | j => g j

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs guard place this back : Word} {rs : List (Word × Nat)} {t : State}

/-- The prologue and the call of ComputeEntrySchnorr. -/
theorem enter (text : Text p m) (room : StackRoom p 4264 104 8 sp) (top : r 4 = sp + 104#64)
    (guarded : StackBlock.Foreign (user p) (CacheVerify.block 104) sp (fs + 40#64) 8)
    (arg : r 7 = this)
    (object : StackBlock.Foreign (user p) (CacheVerify.block 104) sp (this + 48#64) 8)
    (cache : readLE m (this + 48#64) 8 = place) (link : readLE m (sp + 104#64) 8 = back) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (live r sp) heap coreAMD64ComputeEntrySchnorrBase (here + 89#64) t ∧
      t.regs 7 = place ∧ t.regs 6 = sp ∧ t.regs 2 = r 8 ∧ t.regs 1 = r 6 ∧ t.regs 8 = r 2 ∧
      t.regs 9 = r 1 ∧
      Changes (spots sp [(0#64, 104)]) m heap ∧
      Slots heap sp (saved r (readLE m (fs + 40#64) 8) back)) := by
  obtain ⟨code, ex⟩ := text
  have tls : UserSpan p.readable (fs + 40#64) 8 := guarded.1
  have load : UserSpan p.readable (this + 48#64) 8 := object.1
  have low : sp + (CacheVerify.block 104).1 = sp - BitVec.ofNat 64 4264 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have away1 : DisjointRead (sp - BitVec.ofNat 64 4264) 4376 (fs + 40#64) 8 := low ▸ guarded.2
  have away2 : DisjointRead (sp - BitVec.ofNat 64 4264) 4376 (this + 48#64) 8 := low ▸ object.2
  x86_walk code ex room [top, arg, StackReads.foreign away1, StackReads.foreign away2,
    StackReads.foreignTop away1, StackReads.foreignTop away2, cache]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [Eval.WitnessHash.link_eq],
    by rw [Eval.WitnessHash.link_eq]; rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · simp [calleeSaved, live, put_apply, arg]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [link]

/-- The entry is passed to the lookup, which may mark it. -/
theorem lookupSite (h : Point routine sp fs m rs g 89#64 t) (env : Env routine p sp t.mem)
    (this_ : g 3 = this) (entry : g 14 = sp)
    (object : UserSpan p.readable (this + 40#64) 16)
    (cache : readLE t.mem (this + 48#64) 8 = place) :
    CheckedArrives p t (fun u =>
      Calling sp fs g t.mem coreAMD64SignatureCacheGetBase (here + 111#64) u ∧
      u.regs 7 = place ∧ u.regs 6 = sp ∧
      u.regs 2 = readLE t.mem (this + 40#64) 1 ^^^ 1) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  replace cache : readLE mem (this + 48#64) 8 = place := cache
  have r3 : r 3 = this := (kept 3 (by decide)).trans this_
  have r14 : r 14 = sp := (kept 14 (by decide)).trans entry
  have second : UserSpan p.readable (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_block code
  x86_norm [r3, r14, cache]
  rw [top, ← Eval.WitnessHash.link_eq]
  exact ⟨by simpa using object.field 0 1 (by decide), second, env.push, by dsimp only; decide, _,
    .refl, ⟨rfl, rfl, rfl, rfl, by x86_kept kept with []⟩, rfl, rfl,
    CacheVerify.erase_flag mem (this + 40#64)⟩

/-- Without an entry the arguments are passed to the base class. -/
theorem missSite (h : Point routine sp fs m rs g 111#64 t) (env : Env routine p sp t.mem)
    (found : (t.regs 0).truncate 8 = 0#8) :
    CheckedArrives p t (fun u =>
      Calling sp fs g t.mem coreAMD64VerifySchnorrSignatureBase (here + 180#64) u ∧
      u.regs 7 = g 3 ∧ u.regs 6 = g 12 ∧ u.regs 2 = g 5 ∧ u.regs 1 = g 15 ∧
      u.regs 8 = g 13) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  replace found : (r 0).truncate 8 = 0#8 := found
  x86_block code
  rw [found]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_block code
  rw [top]
  exact ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, by x86_kept kept with []⟩, kept 3 (by decide), kept 12 (by decide),
    kept 5 (by decide), kept 15 (by decide), kept 13 (by decide)⟩

/-- An entry in the cache stands for a valid signature. -/
theorem hitSite (h : Point routine sp fs m rs g 111#64 t) (env : Env routine p sp t.mem)
    (found : (t.regs 0).truncate 8 = 1#8) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 120#64 u ∧ u.mem = t.mem ∧
      u.regs 0 = 1) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  replace found : (r 0).truncate 8 = 1#8 := found
  x86_block code
  rw [found]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_block code 120
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl, rfl⟩

/-- The verdict of the base class is returned. A checker without the
permission to add entries does not add one, and no checker adds an invalid
signature. -/
theorem baseSite {ok : Bool} (h : Point routine sp fs m rs g 180#64 t)
    (env : Env routine p sp t.mem) (this_ : g 3 = this)
    (object : UserSpan p.readable (this + 40#64) 1)
    (store : ok = true → readLE t.mem (this + 40#64) 1 = 0)
    (bit : (t.regs 0).truncate 8 = if ok then 1#8 else 0#8) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 120#64 u ∧ u.mem = t.mem ∧
      (u.regs 0).truncate 8 = if ok then 1#8 else 0#8) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  replace store : ok = true → readLE mem (this + 40#64) 1 = 0 := store
  replace bit : (r 0).truncate 8 = if ok then 1#8 else 0#8 := bit
  have r3 : r 3 = this := (kept 3 (by decide)).trans this_
  x86_block code 120
  rw [bit]
  cases ok
  · simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, kept, rfl, df, change⟩, rfl, bit⟩
  · simp (config := { decide := true }) only [↓reduceIte]
    x86_block code 120
    x86_norm [r3, store rfl]
    refine ⟨object, ?_⟩
    simp (config := { decide := true }) only [↓reduceIte]
    x86_block code 120
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df,
      change⟩, rfl, rfl⟩

/-- With the permission to add entries, the entry of a valid signature is passed
to `SignatureCache::Set`. -/
theorem saveSite (h : Point routine sp fs m rs g 180#64 t) (env : Env routine p sp t.mem)
    (this_ : g 3 = this) (entry : g 14 = sp)
    (object : UserSpan p.readable (this + 40#64) 16) (store : readLE t.mem (this + 40#64) 1 ≠ 0)
    (cache : readLE t.mem (this + 48#64) 8 = place) (bit : (t.regs 0).truncate 8 = 1#8) :
    CheckedArrives p t (fun u =>
      Calling sp fs g t.mem coreAMD64SignatureCacheSetBase (here + 202#64) u ∧
      u.regs 7 = place ∧ u.regs 6 = sp) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  replace store : readLE mem (this + 40#64) 1 ≠ 0 := store
  replace cache : readLE mem (this + 48#64) 8 = place := cache
  replace bit : (r 0).truncate 8 = 1#8 := bit
  have r3 : r 3 = this := (kept 3 (by decide)).trans this_
  have r14 : r 14 = sp := (kept 14 (by decide)).trans entry
  have second : UserSpan p.readable (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_block code
  rw [bit]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_block code
  x86_norm [r3]
  refine ⟨by simpa using object.field 0 1 (by decide), ?_⟩
  rw [CacheVerify.store_flag mem _ store]
  simp only [Bool.false_eq_true, ↓reduceIte]
  x86_block code
  x86_norm [r3, r14, cache]
  rw [top, ← Eval.WitnessHash.link_eq]
  exact ⟨second, env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, rfl, rfl, by x86_kept kept with []⟩, rfl, rfl⟩

/-- The function returns true when the entry has been added. -/
theorem savedSite (h : Point routine sp fs m rs g 202#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g 120#64 u ∧ u.mem = t.mem ∧
      u.regs 0 = 1) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as r f mem top kept df change code ex
  x86_block code 120
  x86_block code 120
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl, rfl⟩

/-- With the guard intact the function returns to the caller. -/
theorem finish (h : Point routine sp fs m rs g 120#64 t) (env : Env routine p sp t.mem)
    (room : StackRoom p 4264 104 8 sp) (held : Slots t.mem sp (saved r guard back))
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE t.mem (fs + 40#64) 8 = guard)
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => CallSite (sp + 112#64) fs r back u ∧ u.mem = t.mem ∧
      u.regs 0 = t.regs 0) := by
  tap_open h env t here coreAMD64CachingVerifySchnorrSignature as q f mem top kept df change code ex
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s40, s56, s64, s72, s80, s88, s96, s104, -⟩ := held
  x86_steps 1 code ex room [top, s40, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s56, s64, s72, s80, s88, s96, s104]
  refine ⟨by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, by stack_access room, user,
    rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
