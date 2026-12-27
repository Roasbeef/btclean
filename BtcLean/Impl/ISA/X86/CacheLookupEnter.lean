import BtcLean.Impl.ISA.X86.CacheBody
import BtcLean.Impl.ISA.X86.CacheCalls
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The entry to a lookup in Core's signature cache on x86-64

  SignatureCache::Get saves the registers and the stack guard and takes the
  shared lock of the cache. A program without threads skips the lock.

  Checked claims:
  * The prologue stores the registers and the guard in fixed slots.
  * The lock succeeds, and the code goes on with the same live registers.
-/

namespace BtcLean.Impl.ISA.X86.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables
open Core (CacheImports CacheTable)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreAMD64SignatureCacheGetBase

/-- The function with its 88-byte frame. -/
abbrev frame : Frame where
  base := here
  code := coreAMD64SignatureCacheGet
  table := [(48#64, 3), (56#64, 5), (64#64, 12), (72#64, 13), (80#64, 14)]
  own := 40#64
  depth := 4104
  size := 88
  free := [(18446744073709547512#64, 4144)]

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {m : Memory} {r g : Nat → Word} {f : Flags} {t : State}

/-- The live registers after the prologue. RBX tells whether the program has
threads, RBP is the lock, R12 the cache, R13 asks for the mark and R14 is the
entry. -/
def live (g : Nat → Word) (T : CacheTable) (I : CacheImports) : Nat → Word :=
  fun j => if j = 3 then I.threads else if j = 5 then T.place + 304#64 else if j = 12 then T.place
    else if j = 13 then resize false (g 2) else if j = 14 then g 6 else g j

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) := Body frame p sp fs T I guard back T.quiet

/-- A lookup changes only ranges of the table that a new entry may change. -/
theorem quiet_moving : ∀ x ∈ T.quiet, x ∈ T.moving := by
  simp [CacheTable.quiet, CacheTable.moving]

/-- The prologue. -/
theorem enter (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 88#64)
    (place : r 7 = T.place) (link : readLE m (sp + 88#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t =>
      I.threads = 0 ∧ At p sp fs T I guard back m r (live r T I) 104#64 t ∨
      I.threads ≠ 0 ∧ At p sp fs T I guard back m r (live r T I) 69#64 t) := by
  obtain ⟨code, ex⟩ := w.linked .get
  replace code : Mapped here coreAMD64SignatureCacheGet m := code
  replace ex : UserSpan p.executable here coreAMD64SignatureCacheGet.size := ex
  have room : StackRoom p 4104 88 8 sp := w.room
  have got : UserSpan p.readable (here + 11478448#64) 8 := w.threadSlot.area.1
  have gap1 : DisjointRead (sp - BitVec.ofNat 64 4104) 4200 (here + 11478448#64) 8 :=
    reads w.threadSlot.area.2
  have value1 : readLE m (here + 11478448#64) 8 = I.threads := w.threadSlot.at_
  have tls : UserSpan p.readable (fs + 40#64) 8 := w.guardCell.area.1
  have gap2 : DisjointRead (sp - BitVec.ofNat 64 4104) 4200 (fs + 40#64) 8 :=
    reads w.guardCell.area.2
  have value2 := w.guardCell.at_
  x86_walk code ex room [top, place, StackReads.foreign gap1, StackReads.foreign gap2, value1,
    value2]
  simp only [beq_iff_eq]
  refine branch (now := At p sp fs T I guard back m r (live r T I)) (by decide) fun off =>
    Body.start (F := frame) (os := [(40#64, 48)]) w ⟨rfl, rfl, ?_, rfl, df⟩ ?_ (by decide) ?_
  · simp [calleeSaved, live, put_apply, resize]
  · spot_changes
  · simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [link]

variable {base : Memory} {lib : Library} {post : State → Prop}

/-- The function takes the lock. -/
theorem lock (srv : Serves lib p T)
    (h : At p sp fs T I guard back base r (live r T I) 69#64 t)
    (next : ∀ u, At p sp fs T I guard back base r (live r T I) 104#64 u → Served p lib post u) :
    Served p lib post t := by
  have arrive : CheckedArrives p t (fun u =>
      Calling sp fs (live r T I) t.mem CacheTableCode.readLock.base (here + 77#64) u ∧
        u.regs 7 = T.lock.1 ∧ u.directionFlag = false) := by
    obtain ⟨code, ex⟩ := h.text .get rfl rfl
    have room : StackRoom p 4104 88 8 sp := h.world.room
    cache_open h t as q f mem top kept df
    have r5 : q 5 = T.place + 304#64 := kept 5 (by decide)
    x86_walk code ex room [top, r5]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [Eval.WitnessHash.link_eq],
      by rw [Eval.WitnessHash.link_eq]; rfl, by cache_kept kept with []⟩, rfl, df⟩
  obtain ⟨-, u, path, call, rdi, df⟩ := arrive
  refine .code path (h.world.locking srv (by decide) (by simp) call df (by decide) rdi
    fun v site keep zero => ?_)
  have h2 := h.next quiet_moving site keep (by decide) (by simp)
  have more : CheckedArrives p v (At p sp fs T I guard back base r (live r T I) 104#64) := by
    obtain ⟨code, ex⟩ := h2.text .get rfl rfl
    have keepH := h2
    cache_open h2 v as q f mem top kept df
    replace zero : q 0 = 0 := zero
    x86_block code
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    x86_block code
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, { keepH with
      site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }⟩
  obtain ⟨-, w, path2, done⟩ := more
  exact .code path2 (next w done)

end BtcLean.Impl.ISA.X86.CacheLookup
