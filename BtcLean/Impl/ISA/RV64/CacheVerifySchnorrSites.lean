import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CacheVerifyStack
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The blocks of the caching Schnorr verifier on RV64

  CachingTransactionSignatureChecker::VerifySchnorrSignature computes the entry
  of the signature and looks it up. It calls the function of the base class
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

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreSpend (Calling CallSite)
open CoreTap (skip)
open Eval.WitnessHash (below saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreRV64CachingVerifySchnorrSignatureBase

/-- The function with its 112-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64CachingVerifySchnorrSignature
  size := 4208

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 96#64) (r 8)
  let m := storeLE 8 m (sp + 88#64) (r 9)
  let m := storeLE 8 m (sp + 80#64) (r 18)
  let m := storeLE 8 m (sp + 72#64) (r 19)
  let m := storeLE 8 m (sp + 64#64) (r 20)
  let m := storeLE 8 m (sp + 0#64) (r 11)
  let m := storeLE 8 m (sp + 8#64) (r 12)
  let m := storeLE 8 m (sp + 56#64) guard
  let m := storeLE 8 m (sp + 104#64) (r 1)
  let m := storeLE 8 m (sp + 24#64) 0
  let m := storeLE 8 m (sp + 32#64) 0
  let m := storeLE 8 m (sp + 40#64) 0
  storeLE 8 m (sp + 48#64) 0

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(64#64, 20), (72#64, 19), (80#64, 18), (88#64, 9), (96#64, 8), (104#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 56#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. S0 holds the checker, S1 the key, S2
the signature hash, S3 the address of the entry and S4 the one of the guard. -/
def live (g : Nat → Word) (sp cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 10 else if j = 9 then g 13 else if j = 18 then g 14
    else if j = 19 then sp + 24#64 else if j = 20 then cell else g j

variable {p : Permissions} {sp cell this place : Word} {m : Memory} {r g : Nat → Word} {t : State}
  {rs : List (Word × Nat)} {guard : Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 112)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 112)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 112) :
      Changes (spots sp [(0#64, 112)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 112)) (by simp) fit b v)
  unfold framed
  iterate 13
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The span of the signature is at the start of the frame. -/
theorem framed_span (m : Memory) (sp guard : Word) (r : Nat → Word) :
    readLE (framed m sp guard r) (sp + 0#64) 8 = r 11 ∧
      readLE (framed m sp guard r) (sp + 8#64) 8 = r 12 := by
  constructor <;>
    simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The prologue and the call of ComputeEntrySchnorr. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 112#64)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0)
    (even : (r 10).toNat % 8 = 0) (object : Foreign routine p sp (r 10 + 48#64) 8)
    (cache : readLE m (r 10 + 48#64) 8 = place) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      Calling sp (live r sp cell) (framed m sp (readLE m cell 8) r) coreRV64ComputeEntrySchnorrBase
        (here + 68#64) t ∧
      t.regs 10 = place ∧ t.regs 11 = sp + 24#64 ∧ t.regs 12 = r 14 ∧ t.regs 13 = r 11 ∧
      t.regs 14 = r 12 ∧ t.regs 15 = r 13) := by
  have code : Mapped here coreRV64CachingVerifySchnorrSignature m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 10009932#64) 8 := got
  replace link : readLE m (here + 10009932#64) 8 = cell := link
  rv_window code ex
  rv_tap_put env code ex here coreRV64CachingVerifySchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.ofNat_eq_ofNat]
  simp (disch := decide) only [skip object, cache]
  refine ⟨⟨aligned_add even (by decide) (by decide), object.1⟩, ?_⟩
  iterate 4 rv_tap_put env code ex here coreRV64CachingVerifySchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  iterate 2 rv_tap_put env code ex here coreRV64CachingVerifySchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  iterate 6 rv_tap_put env code ex here coreRV64CachingVerifySchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, shape, saved_all.mpr ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The entry is passed to the lookup, which may mark it. -/
theorem lookupSite (h : Point routine sp m rs g 68#64 t) (env : Env routine p sp t.mem)
    (this_ : g 8 = this) (entry : g 19 = sp + 24#64) (even : this.toNat % 8 = 0)
    (object : Span p.readable (this + 40#64) 16)
    (cache : readLE t.mem (this + 48#64) 8 = place) :
    CheckedArrives p t (fun u =>
      Calling sp g t.mem coreRV64SignatureCacheGetBase (here + 84#64) u ∧
      u.regs 10 = place ∧ u.regs 11 = sp + 24#64 ∧
      u.regs 12 = readLE t.mem (this + 40#64) 1 ^^^ 1) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace cache : readLE mem (this + 48#64) 8 = place := cache
  have r8 : q 8 = this := (kept 8 (by decide)).trans this_
  have r19 : q 19 = sp + 24#64 := (kept 19 (by decide)).trans entry
  have second : Span p.readable (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  rv_window code ex
  simp only [r8, BitVec.ofNat_eq_ofNat, cache]
  exact ⟨⟨Nat.mod_one _, by simpa using object.field 0 1 (by decide)⟩,
    ⟨aligned_add even (by decide) (by decide), second⟩, _, .refl,
    ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, rfl, r19, rfl⟩

/-- Without an entry the arguments are passed to the base class. -/
theorem missSite {data len : Word} (h : Point routine sp m rs g 84#64 t)
    (env : Env routine p sp t.mem) (found : t.regs 10 = 0)
    (first : readLE t.mem (sp + 0#64) 8 = data) (last : readLE t.mem (sp + 8#64) 8 = len) :
    CheckedArrives p t (fun u =>
      Calling sp g t.mem coreRV64VerifySchnorrSignatureBase (here + 134#64) u ∧
      u.regs 10 = g 8 ∧ u.regs 11 = data ∧ u.regs 12 = len ∧ u.regs 13 = g 9 ∧
      u.regs 14 = g 18) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace found : q 10 = 0 := found
  replace first : readLE mem (sp + 0#64) 8 = data := first
  replace last : readLE mem (sp + 8#64) 8 = len := last
  rw [BitVec.add_zero] at first
  have low := env.get (o := 0#64) (n := 8) (by decide)
  rw [BitVec.add_zero] at low
  rv_window code ex
  simp (config := { decide := true }) only [found, ↓reduceIte]
  rv_window code ex
  simp only [top, BitVec.ofNat_eq_ofNat, first, last]
  exact ⟨low, env.get (by decide), _, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩,
    kept 8 (by decide), rfl, rfl, kept 9 (by decide), kept 18 (by decide)⟩

/-- An entry in the cache stands for a valid signature. The guard is intact. -/
private theorem hitCheck (h : Point routine sp m rs g 84#64 t) (env : Env routine p sp t.mem)
    (found : t.regs 10 = 1) (own : readLE t.mem (sp + 56#64) 8 = guard) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 100#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = 1) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace found : q 10 = 1 := found
  replace own : readLE mem (sp + 56) 8 = guard := own
  have r20 : q 20 = cell := (kept 20 (by decide)).trans global
  rv_window code ex
  simp (config := { decide := true }) only [found, ↓reduceIte]
  rv_window code ex
  simp only [top, r20, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- The verdict of the base class is returned. A checker without the
permission to add entries does not add one, and no checker adds an invalid
signature. -/
private theorem baseCheck {ok : Bool} (h : Point routine sp m rs g 134#64 t)
    (env : Env routine p sp t.mem) (this_ : g 8 = this)
    (object : Span p.readable (this + 40#64) 1)
    (store : ok = true → readLE t.mem (this + 40#64) 1 = 0)
    (bit : t.regs 10 = if ok then 1 else 0) (own : readLE t.mem (sp + 56#64) 8 = guard)
    (global : g 20 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 100#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = if ok then 1 else 0) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace store : ok = true → readLE mem (this + 40#64) 1 = 0 := store
  replace bit : q 10 = if ok then 1 else 0 := bit
  replace own : readLE mem (sp + 56) 8 = guard := own
  have r8 : q 8 = this := (kept 8 (by decide)).trans this_
  have r20 : q 20 = cell := (kept 20 (by decide)).trans global
  rv_window code ex
  cases ok
  · replace bit : q 10 = 0 := bit
    simp (config := { decide := true }) only [bit, ↓reduceIte]
    rv_window code ex
    simp only [top, r20, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, bit⟩
  · replace bit : q 10 = 1 := bit
    replace store := store rfl
    simp (config := { decide := true }) only [bit, ↓reduceIte]
    rv_window code ex
    simp only [r8, BitVec.ofNat_eq_ofNat, store]
    refine ⟨⟨Nat.mod_one _, object⟩, ?_⟩
    simp (config := { decide := true }) only [↓reduceIte]
    rv_window code ex
    simp only [top, r20, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- With the permission to add entries, the entry of a valid signature is passed
to `SignatureCache::Set`. -/
theorem saveSite (h : Point routine sp m rs g 134#64 t) (env : Env routine p sp t.mem)
    (this_ : g 8 = this) (entry : g 19 = sp + 24#64) (even : this.toNat % 8 = 0)
    (object : Span p.readable (this + 40#64) 16) (store : readLE t.mem (this + 40#64) 1 ≠ 0)
    (cache : readLE t.mem (this + 48#64) 8 = place) (bit : t.regs 10 = 1) :
    CheckedArrives p t (fun u =>
      Calling sp g t.mem coreRV64SignatureCacheSetBase (here + 150#64) u ∧
      u.regs 10 = place ∧ u.regs 11 = sp + 24#64) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace store : readLE mem (this + 40#64) 1 ≠ 0 := store
  replace cache : readLE mem (this + 48#64) 8 = place := cache
  replace bit : q 10 = 1 := bit
  have r8 : q 8 = this := (kept 8 (by decide)).trans this_
  have r19 : q 19 = sp + 24#64 := (kept 19 (by decide)).trans entry
  have second : Span p.readable (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  rv_window code ex
  simp (config := { decide := true }) only [bit, ↓reduceIte]
  rv_window code ex
  simp only [r8, BitVec.ofNat_eq_ofNat]
  refine ⟨⟨Nat.mod_one _, by simpa using object.field 0 1 (by decide)⟩, ?_⟩
  simp only [beq_iff_eq]
  rw [ite_eq_right (show ¬readLE mem (this + 40#64) 1 = 0#64 from store)]
  rv_window code ex
  simp only [r8, BitVec.ofNat_eq_ofNat, cache]
  exact ⟨⟨aligned_add even (by decide) (by decide), second⟩, _, .refl,
    ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, rfl, r19⟩

/-- The guard is intact when the entry has been added. -/
private theorem savedCheck (h : Point routine sp m rs g 150#64 t) (env : Env routine p sp t.mem)
    (own : readLE t.mem (sp + 56#64) 8 = guard) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => Point routine sp m rs g 100#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = 1) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  replace own : readLE mem (sp + 56) 8 = guard := own
  have r20 : q 20 = cell := (kept 20 (by decide)).trans global
  rv_window code ex
  rv_window code ex
  simp only [top, r20, own, same]
  refine ⟨env.get (by decide), live, ?_⟩
  simp only [BitVec.xor_self]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- The epilogue returns to the caller. -/
private theorem leave (h : Point routine sp m rs g 100#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd → g j = r j) :
    Returns p t (fun u => CallSite (sp + 112#64) r (r 1) u ∧ u.mem = t.mem ∧
      u.regs 10 = t.regs 10) := by
  rv_tap_open h env t here coreRV64CachingVerifySchnorrSignature as q mem top kept change code ex
  have exec : Need (some p) (fun p =>
    TextAccess p here coreRV64CachingVerifySchnorrSignature.size) := Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 6 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s4, s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ CoreSha.saved) (no : j ∉ table.map Prod.snd) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨⟨(congrArg (· &&& ~~~1) ra).trans even, rfl, saved_all.mpr ?_⟩, trivial⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- After a hit the function returns true to the caller. -/
theorem hit (h : Point routine sp m rs g 84#64 t) (env : Env routine p sp t.mem)
    (found : t.regs 10 = 1) (held : Kept t.mem sp guard r) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ CallSite (sp + 112#64) r (r 1) u ∧ u.mem = t.mem ∧
      u.regs 10 = 1 := by
  obtain ⟨u, path, pt, mem, res⟩ := hitCheck h env found held.guard global live same
  obtain ⟨before, v, more, -, last, site, vmem, bit⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), site, vmem.trans mem, bit.trans res⟩

/-- After the function of the base class it returns that verdict. -/
theorem resume {ok : Bool} (h : Point routine sp m rs g 134#64 t) (env : Env routine p sp t.mem)
    (this_ : g 8 = this) (object : Span p.readable (this + 40#64) 1)
    (store : ok = true → readLE t.mem (this + 40#64) 1 = 0)
    (bit : t.regs 10 = if ok then 1 else 0)
    (held : Kept t.mem sp guard r) (global : g 20 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE t.mem cell 8 = guard) (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ CallSite (sp + 112#64) r (r 1) u ∧ u.mem = t.mem ∧
      u.regs 10 = if ok then 1 else 0 := by
  obtain ⟨u, path, pt, mem, res⟩ :=
    baseCheck h env this_ object store bit held.guard global live same
  obtain ⟨before, v, more, -, last, site, vmem, bit⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), site, vmem.trans mem, bit.trans res⟩

/-- After the entry has been added the function returns true to the caller. -/
theorem saved (h : Point routine sp m rs g 150#64 t) (env : Env routine p sp t.mem)
    (held : Kept t.mem sp guard r) (global : g 20 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1)
    (rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd → g j = r j) :
    ∃ u, CheckedTrace p t u ∧ CallSite (sp + 112#64) r (r 1) u ∧ u.mem = t.mem ∧
      u.regs 10 = 1 := by
  obtain ⟨u, path, pt, mem, res⟩ := savedCheck h env held.guard global live same
  obtain ⟨before, v, more, -, last, site, vmem, bit⟩ :=
    leave pt (mem ▸ env) (mem ▸ held) even rest
  exact ⟨v, path.trans (more.tail last), site, vmem.trans mem, bit.trans res⟩

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
