import BtcLean.Impl.ISA.X86.CacheBody
import BtcLean.Impl.ISA.X86.CacheCalls
import BtcLean.Impl.ISA.X86.StackHold

/-!
  # The entry of SignatureCache::Set on x86-64

  The function takes the lock, copies the entry to the stack and inserts it.
  This module has the prologue and the lock.

  Checked claims:
  * The prologue saves the registers and the stack guard.
  * The function takes the lock.
-/

namespace BtcLean.Impl.ISA.X86.CacheStore

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables
open Core (CacheImports CacheTable)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreAMD64SignatureCacheSetBase

/-- The function with its 56-byte frame. The block has room for the
insertion. -/
abbrev frame : Frame where
  base := here
  code := coreAMD64SignatureCacheSet
  table := [(24#64, 3), (32#64, 5), (40#64, 12), (48#64, 13)]
  own := 8#64
  depth := 4104
  size := 56
  free := [(18446744073709547512#64, 4104)]

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m : Memory} {r g : Nat → Word} {f : Flags} {t : State} {lib : Library}
  {post : State → Prop}

/-- The live registers after the prologue. RBX is the cache, RBP the entry, R12
tells whether the program has threads and R13 is the lock. -/
def live (g : Nat → Word) (T : CacheTable) (I : CacheImports) : Nat → Word :=
  fun j => if j = 3 then T.place else if j = 5 then g 6 else if j = 12 then I.threads
    else if j = 13 then T.place + 304#64 else g j

/-- The facts at a point of the function. -/
abbrev At (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) := Body frame p sp fs T I guard back T.moving

/-- The prologue. -/
theorem enter (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 56#64)
    (place : r 7 = T.place) (link : readLE m (sp + 56#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t =>
      I.threads = 0 ∧ Changes (spots sp [(8#64, 48)]) m t.mem ∧
        At p sp fs T I guard back m r (live r T I) 68#64 t ∨
      I.threads ≠ 0 ∧ Changes (spots sp [(8#64, 48)]) m t.mem ∧
        At p sp fs T I guard back m r (live r T I) 55#64 t) := by
  obtain ⟨code, ex⟩ := w.linked .set
  replace code : Mapped here coreAMD64SignatureCacheSet m := code
  replace ex : UserSpan p.executable here coreAMD64SignatureCacheSet.size := ex
  have room : StackRoom p 4104 56 8 sp := w.room
  have got : UserSpan p.readable (here + 11478016#64) 8 := w.threadSlot.area.1
  have gap1 : DisjointRead (sp - BitVec.ofNat 64 4104) 4168 (here + 11478016#64) 8 :=
    reads w.threadSlot.area.2
  have value1 : readLE m (here + 11478016#64) 8 = I.threads := w.threadSlot.at_
  have tls : UserSpan p.readable (fs + 40#64) 8 := w.guardCell.area.1
  have gap2 : DisjointRead (sp - BitVec.ofNat 64 4104) 4168 (fs + 40#64) 8 :=
    reads w.guardCell.area.2
  have value2 := w.guardCell.at_
  x86_walk code ex room [top, place, StackReads.foreign gap1, StackReads.foreign gap2, value1,
    value2]
  simp only [beq_iff_eq]
  refine branch (now := fun off t => Changes (spots sp [(8#64, 48)]) m t.mem ∧
    At p sp fs T I guard back m r (live r T I) off t) (by decide) fun off => ?_
  have keep : Changes (spots sp [(8#64, 48)]) m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 m (sp + 48#64) (r 13)) (sp + 40#64) (r 12)) (sp + 32#64) (r 5)) (sp + 24#64)
        (r 3)) (sp + 8#64) guard) := by
    spot_changes
  refine ⟨keep, Body.start (F := frame) w ⟨rfl, rfl, ?_, rfl, df⟩ keep (by decide) ?_⟩
  · simp [calleeSaved, live, put_apply]
  · simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [link]

/-- The function takes the lock. -/
theorem lock (srv : Serves lib p T)
    (h : At p sp fs T I guard back base r (live r T I) 55#64 t)
    (next : ∀ u, At p sp fs T I guard back base r (live r T I) 68#64 u →
      Changes (spots sp [low] ++ [T.lock]) t.mem u.mem → Served p lib post u) :
    Served p lib post t := by
  have arrive : CheckedArrives p t (fun u =>
      Calling sp fs (live r T I) t.mem CacheTableCode.writeLock.base (here + 63#64) u ∧
        u.regs 7 = T.lock.1 ∧ u.directionFlag = false) := by
    obtain ⟨code, ex⟩ := h.text .set rfl rfl
    have room : StackRoom p 4104 56 8 sp := h.world.room
    cache_open h t as q f mem top kept df
    have r13 : q 13 = T.place + 304#64 := kept 13 (by decide)
    x86_walk code ex room [top, r13]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [Eval.WitnessHash.link_eq],
      by rw [Eval.WitnessHash.link_eq]; rfl, by cache_kept kept with []⟩, rfl, df⟩
  obtain ⟨-, u, path, call, rdi, df⟩ := arrive
  refine .code path (h.world.locking srv (by decide) (by simp) call df (by decide) rdi
    fun v site keep zero => ?_)
  have h2 := h.next (fun _ mem => mem) site keep (by decide) (by simp [CacheTable.moving])
  have more : CheckedArrives p v (fun w => w.mem = v.mem ∧
      At p sp fs T I guard back base r (live r T I) 68#64 w) := by
    obtain ⟨code, ex⟩ := h2.text .set rfl rfl
    have keepH := h2
    cache_open h2 v as q f mem top kept df
    replace zero : q 0 = 0 := zero
    x86_block code
    simp (config := { decide := true }) only [zero, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, { keepH with
      site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }⟩
  obtain ⟨-, w, path2, same, done⟩ := more
  exact .code path2 (next w done (same ▸ keep))

end BtcLean.Impl.ISA.X86.CacheStore
