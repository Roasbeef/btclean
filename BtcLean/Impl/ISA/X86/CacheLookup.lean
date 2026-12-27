import BtcLean.Impl.ISA.X86.CacheLookupScan

/-!
  # A lookup in Core's signature cache on x86-64

  This is the proof about the machine code of SignatureCache::Get. The caller
  asks for one entry and may allow the code to mark it.

  Checked claims:
  * The function returns to its caller with zero or one.
  * It returns one only if the table has the entry.
  * It changes its stack block, the lock and the marks. It changes no entry.
-/

namespace BtcLean.Impl.ISA.X86.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open Hasher (user)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back b : Word}
  {base m : Memory} {r : Nat → Word} {f : Flags} {t : State} {lib : Library}
  {post : State → Prop}

/-- The return of a lookup with the result `b`. -/
structure Closed (sp fs : Word) (T : CacheTable) (base : Memory) (r : Nat → Word) (back b : Word)
    (u : State) : Prop where
  /-- The caller continues with its registers. -/
  site : CallSite (sp + 96#64) fs r back u
  /-- The result. -/
  result : u.regs 0 = b
  /-- Only the stack block, the lock and the marks have changed. -/
  mem : Changes (spots sp [frame.zone] ++ T.quiet) base u.mem

/-- The code releases the lock. -/
theorem unlock (srv : Serves lib p T)
    (h : At p sp fs T I guard back base r (found r T I b) 320#64 t)
    (next : ∀ u, At p sp fs T I guard back base r (found r T I b) 333#64 u →
      Served p lib post u) : Served p lib post t := by
  have arrive : CheckedArrives p t (fun u =>
      At p sp fs T I guard back base r (found r T I b) 333#64 u ∨
      Calling sp fs (found r T I b) t.mem CacheTableCode.unlock.base (here + 333#64) u ∧
        u.regs 7 = T.lock.1 ∧ u.directionFlag = false) := by
    obtain ⟨code, ex⟩ := h.text .get rfl rfl
    have room : StackRoom p 4104 88 8 sp := h.world.room
    have keepH := h
    cache_open h t as q f mem top kept df
    have r3 : q 3 = I.threads := kept 3 (by decide)
    have r5 : q 5 = T.place + 304#64 := kept 5 (by decide)
    x86_loads code room [r3]
    split
    · exact ⟨by dsimp only; decide, _, .refl, .inl { keepH with
        site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }⟩
    · x86_walk code ex room [top, r5]
      exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨rfl, rfl, by rw [Eval.WitnessHash.link_eq],
        by rw [Eval.WitnessHash.link_eq]; rfl, by cache_kept kept with []⟩, rfl, df⟩⟩
  obtain ⟨-, u, path, done | ⟨call, rdi, df⟩⟩ := arrive
  · exact .code path (next u done)
  · exact .code path (h.world.locking srv (by decide) (by simp) call df (by decide) rdi
      fun v site keep _ => next v (h.next quiet_moving site keep (by decide) (by simp)))

/-- The stack guard is intact and the function returns. -/
theorem leave (h : At p sp fs T I guard back base r (found r T I b) 333#64 t)
    (small : (b.truncate 32).zeroExtend 64 = b) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p t (Closed sp fs T base r back b) := by
  obtain ⟨code, ex⟩ := h.text .get rfl rfl
  have room : StackRoom p 4104 88 8 sp := h.world.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := h.world.guardCell.area.1
  have value := h.world.guardCell.at_
  have held := h.kept
  have keep := h.mem
  cache_open h t as q f mem top kept df
  replace value : readLE mem (fs + 40#64) 8 = guard := value
  simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons] at held
  obtain ⟨s40, s88, s48, s56, s64, s72, s80, -⟩ := held
  have r12 : q 12 = b := kept 12 (by decide)
  x86_loads code room [top, s40, value]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_loads code room [top, s88, s48, s56, s64, s72, s80, r12, small]
  refine ⟨user, ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, rfl, keep⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, kept 15 (by decide)⟩

/-- `SignatureCache::Get` returns zero or one. It returns one only if the table
has the entry. The caller has a lock that no other thread holds. -/
theorem get (srv : Serves lib p T) (w : World p frame.zone sp fs T I guard m)
    (top : r 4 = sp + 88#64) (place : r 7 = T.place) (link : readLE m (sp + 88#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) (user : back.toNat < 2 ^ 47)
    (entry : StackBlock.Foreign (Hasher.user p) frame.zone sp (r 6) 32)
    (still : Clear T.quiet (r 6) 32)
    (next : ∀ u b, b = 0 ∨ b = 1 ∧ T.Contains m (argument m (r 6) 32#64) →
      Closed sp fs T m r back b u → Served p lib post u) :
    Served p lib post ⟨here, r, f, m, fs⟩ := by
  have locked (t : State) (h : At p sp fs T I guard back m r (live r T I) 104#64 t) :
      Served p lib post t := by
    obtain ⟨-, u, path, ready, locs, -, place, slots, last⟩ := places h entry.1
    obtain ⟨-, v, path2, b, sound, done⟩ := scanAll 7 (by decide : 0 + (7 + 1) = 8)
      ⟨ready, locs, place.trans (BitVec.add_zero sp).symm, slots, last⟩ entry.1 entry.2 still
    refine .code (path.trans path2) (unlock srv done fun w done => ?_)
    obtain ⟨-, x, path3, closed⟩ := leave done
      (by rcases sound with rfl | ⟨rfl, -⟩ <;> decide) user
    exact .code path3 (next x b sound closed)
  obtain ⟨-, t, path, ⟨-, h⟩ | ⟨-, h⟩⟩ := enter (f := f) w top place link df
  · exact .code path (locked t h)
  · exact .code path (lock srv h fun u h => locked u h)

end BtcLean.Impl.ISA.X86.CacheLookup
