import BtcLean.Impl.ISA.X86.CacheAgingSweep

/-!
  # The code that ages Core's signature cache on x86-64

  The insertion of an entry calls this function first. The function counts down
  and now and then marks old entries as free.

  Checked claims:
  * The function returns to its caller. It changes its stack block, the
    counter, the marks and the ages. It changes no entry.
-/

namespace BtcLean.Impl.ISA.X86.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m : Memory} {r : Nat → Word} {f : Flags} {t : State}

/-- After the loops the code reads the next value of the counter. -/
theorem settle (h : At p sp fs T I guard back base r 261#64 t) :
    CheckedArrives p t (At p sp fs T I guard back base r 264#64) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have load := (h.world.object 292#64 4 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object
  x86_loads code room [object] 264
  exact ⟨by dsimp only; decide, _, .refl, ⟨{ keepH with
    site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩⟩

/-- The code stores the counter. -/
theorem store (h : At p sp fs T I guard back base r 264#64 t) :
    CheckedArrives p t (At p sp fs T I guard back base r 267#64) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have write := (h.world.object 288#64 4 (by decide)).2.1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object
  x86_block code
  x86_norm [object]
  exact ⟨write, by dsimp only; decide, _, .refl, ⟨keepH.next (os := []) (qs := [T.counter])
    touched_moving ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ storeLE_changes (by simp)
    (by simp), object⟩⟩

/-- The stack guard is intact and the function returns. -/
theorem leave (h : At p sp fs T I guard back base r 267#64 t) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => CallSite (sp + 32#64) fs r back u ∧
      Changes (spots sp [frame.zone] ++ touched T) base u.mem) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := h.world.guardCell.area.1
  have value := h.world.guardCell.at_
  have held := h.kept
  have keep := h.mem
  cache_open h t as q f mem top kept df
  replace value : readLE mem (fs + 40#64) 8 = guard := value
  simp only [Slots, Frame.values, List.map_nil, List.forall_mem_cons] at held
  obtain ⟨s8, s24, -⟩ := held
  x86_loads code room [top, s8, value]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_loads code room [top, s24]
  exact ⟨user, ⟨rfl, rfl, by cache_kept kept with [], rfl, df⟩, keep⟩

/-- The function returns. The entries of the table keep their values. -/
theorem age (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 24#64)
    (place : r 7 = T.place + 208#64) (link : readLE m (sp + 24#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun u => CallSite (sp + 32#64) fs r back u ∧
      Changes (spots sp [frame.zone] ++ touched T) m u.mem) := by
  have done {t : State} (h : At p sp fs T I guard back m r 264#64 t) :
      CheckedArrives p t (fun u => CallSite (sp + 32#64) fs r back u ∧
        Changes (spots sp [frame.zone] ++ touched T) m u.mem) := by
    obtain ⟨low, u, path, h⟩ := store h
    obtain ⟨-, v, rest, out⟩ := leave h user
    exact ⟨low, v, path.trans rest, out⟩
  have pos := w.layout.pos
  obtain ⟨low, t, path, h | ⟨h, zero⟩⟩ := enter (f := f) w top place link df
  · obtain ⟨-, u, rest, out⟩ := done h
    exact ⟨low, u, path.trans rest, out⟩
  obtain ⟨-, u, path2, h⟩ := countStart h zero
  obtain ⟨-, v, path3, h⟩ := countAll (T.size - 1) 0 (by omega) h
  obtain ⟨-, x, path4, h | h⟩ := choose h
  · obtain ⟨-, y, rest, out⟩ := done h
    exact ⟨low, y, (((path.trans path2).trans path3).trans path4).trans rest, out⟩
  obtain ⟨-, y, path5, h⟩ := sweepAll (T.size - 1) 0 (by omega) h
  obtain ⟨-, z, path6, h⟩ := settle h
  obtain ⟨-, w, rest, out⟩ := done h
  exact ⟨low, w, (((((path.trans path2).trans path3).trans path4).trans path5).trans path6).trans
    rest, out⟩

end BtcLean.Impl.ISA.X86.CacheAging
