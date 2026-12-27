import BtcLean.Impl.ISA.X86.CacheLock
import BtcLean.Impl.ISA.X86.CacheWorld
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CoreShaLibrary

/-!
  # The calls that the code of the signature cache makes on x86-64

  The code calls only the lock functions of the C library. It compares and
  copies entries itself, and it changes the marks with locked instructions.

  Checked claims:
  * Each call returns to its caller and changes only the stack below the
    caller's frame and the lock.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (CacheImports CacheTable)
open Eval.WitnessHash (below)
open StackBlock (Within spots)

/-- The library has the functions that the code of the signature cache calls. -/
structure Serves (lib : Library) (p : Permissions) (T : CacheTable) : Prop where
  /-- memcpy and the functions that hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The lock functions. -/
  locks : lib.Covers (CacheLock.library p T)

variable {lib : Library} {p : Permissions} {z : Word × Nat} {sp fs back : Word}
  {T : CacheTable} {I : CacheImports} {guard : Word} {m : Memory} {g : Nat → Word}
  {u : State} {post : State → Prop}

/-- The return link and the 4 KiB below it. -/
abbrev low : Word × Nat := (below.1, 4104)

/-- A call of a lock function takes or releases the lock. -/
theorem World.locking (w : World p z sp fs T I guard m) (srv : Serves lib p T)
    (room : Within z [low]) {f : CacheTableCode}
    (one : f ∈ [CacheTableCode.readLock, .writeLock, .unlock])
    (call : Calling sp fs g m f.base back u) (df : u.directionFlag = false)
    (link : back.toNat < 2 ^ 47) (lock : u.regs 7 = T.lock.1)
    (k : ∀ v, CallSite sp fs g back v → Changes (spots sp [low] ++ [T.lock]) m v.mem →
      v.regs 0 = 0 → Served p lib post v) : Served p lib post u := by
  have own := w.object 304#64 56 (by decide)
  have shape : sp - 8 - BitVec.ofNat 64 4096 = sp + low.1 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have push : Changes (spots sp [low]) m (storeLE 8 m (sp - 8) back) := by
    rw [Eval.WitnessHash.link_eq]
    exact StackBlock.spotStore (r := low) (by simp) (by decide) m back
  have gap : DisjointRead (sp + low.1) low.2 T.lock.1 T.lock.2 :=
    own.2.2.clear room (sp + low.1, low.2) (by simp [spots])
  have scratch {ok : Word → Prop} (h : UserSpan ok (sp + z.1) z.2) :
      UserSpan ok (sp - 8 - BitVec.ofNat 64 4096) (4096 + 8) := by
    rw [shape]; exact part h _ _ (room low (by simp))
  refine .cover srv.locks (s := u) {
    entry := ⟨f, one, call.pc, ?_, (w.linked f).2⟩
    stack := call.entry df w.aligned link (scratch w.read) (scratch w.write)
    lock := lock
    target := ⟨own.1, own.2.1, by rw [call.top]; exact shape ▸ gap⟩ } ?_
  · exact ((w.within (os := [low]) (call.mem ▸ push) room).linked f).1
  rintro v ⟨ret, zero, change⟩
  refine k v (call.returned ret) ?_ zero
  have first : Changes (spots sp [low] ++ [T.lock]) m u.mem :=
    call.mem ▸ push.mono fun _ mem => List.mem_append_left _ mem
  refine first.trans (change.parts fun x mem => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨(sp + low.1, low.2), by simp [spots], ?_⟩
    rw [call.top, show sp - 8 - 4096 = sp + low.1 from shape]
    exact .head (by decide)
  · exact ⟨T.lock, by simp, .refl⟩

end BtcLean.Impl.ISA.X86.CacheTables
