import BtcLean.Impl.ISA.X86.CacheInsertAge
import BtcLean.Impl.ISA.X86.CacheInsertRehash

/-!
  # The insertion into Core's signature cache on x86-64

  This is the proof about the machine code of CuckooCache::cache::insert.

  Checked claims:
  * The function returns to its caller. It changes its stack block and the
    table.
  * If every entry of the table and the new entry meet a condition, then every
    entry of the table meets it afterwards.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open ShaReply (argument)
open StackBlock (Within spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m : Memory} {r : Nat → Word} {f : Flags} {t : State} {P : List UInt8 → Prop} {n : Nat}

/-- The rounds end, because each one counts a move. -/
theorem rounds (k : Nat) (left : T.depth.toNat ≤ n + k) (more : n < T.depth.toNat)
    (byte : T.depth.toNat < 256) (h : Round p sp fs T I guard back base r P n 427#64 t) :
    CheckedArrives p t (Settled p sp fs T I guard back base r P 328#64) := by
  induction k generalizing n t with
  | zero => omega
  | succ k ih =>
    obtain ⟨user, u, path, h⟩ := searchStart h
    obtain ⟨-, u, path2, h | ⟨i, h⟩⟩ := searchAll 7 (by decide) h
    · obtain ⟨-, u, path3, j, few, index, h⟩ := pick h
      obtain ⟨-, u, path4, i, h⟩ := swap h few index
      obtain ⟨-, u, path5, h⟩ := turnOver h
      obtain ⟨-, u, path6, ⟨more, h⟩ | h⟩ := rehash h (by omega)
      · obtain ⟨-, u, path7, h⟩ := ih (by omega) more h
        exact ⟨user, u, (((((path.trans path2).trans path3).trans path4).trans path5).trans
          path6).trans path7, h⟩
      · exact ⟨user, u, ((((path.trans path2).trans path3).trans path4).trans path5).trans
          path6, h⟩
    · obtain ⟨-, u, path3, h⟩ := filled h
      exact ⟨user, u, (path.trans path2).trans path3, h⟩

/-- The stack guard is intact and the function returns. -/
theorem leave (h : Settled p sp fs T I guard back base r P 328#64 t) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => CallSite (sp + 208#64) fs r back u ∧
      Changes (spots sp [frame.zone] ++ T.moving) base u.mem ∧ T.Sound P u.mem) := by
  obtain ⟨⟨h, object⟩, kept_⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := h.world.guardCell.area.1
  have value := h.world.guardCell.at_
  have held := h.kept
  have keep := h.mem
  cache_open h t as q f mem top kept df
  replace value : readLE mem (fs + 40#64) 8 = guard := value
  simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons] at held
  obtain ⟨s136, s200, s152, s160, s168, s176, s184, s192, -⟩ := held
  x86_loads code room [top, s136, value]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_loads code room [top, s200, s152, s160, s168, s176, s184, s192]
  refine ⟨user, ⟨rfl, rfl, calleeSaved_all.mpr ?_, rfl, df⟩, keep, kept_.sound⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CuckooCache::cache::insert` returns to its caller. If the entries of the
table and the new entry meet the condition, then all entries meet it after the
insertion. -/
theorem insert (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 200#64)
    (place : r 7 = T.place + 208#64) (link : readLE m (sp + 200#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) (user : back.toNat < 2 ^ 47)
    (entry : UserSpan p.readable (sp + 208#64) 32) (sound : T.Sound P m)
    (ok : P (argument m (sp + 208#64) 32#64)) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun u => CallSite (sp + 208#64) fs r back u ∧
      Changes (spots sp [frame.zone] ++ T.moving) m u.mem ∧ T.Sound P u.mem) := by
  have byte : T.depth.toNat < 256 := by
    rw [← w.fields.depthAt]
    exact Core.read_byte _ _
  obtain ⟨low, t, path, q, g, heap, rfl, at_, object, changed, copied⟩ :=
    enter (f := f) w top place link
    df entry
  have same : T.Sound P heap := sound.after w.layout (rs := spots sp [(32#64, 168)] ++ [])
    (by simpa using changed) (clearSlots w (by decide) (by simp))
  obtain ⟨-, u, path2, h, held⟩ := aged at_ object ⟨same, by rw [copied]; exact ok⟩
  obtain ⟨-, v, path3, h, one, two⟩ := places h held
  have start : Scan p sp fs T I guard back m r P 232#64 0 v :=
    ⟨h, one.trans (by simp [word]), two⟩
  have go {x : State} (more : CheckedTrace p v x)
      (h : Settled p sp fs T I guard back m r P 328#64 x) :
      CheckedArrives p ⟨here, r, f, m, fs⟩ (fun u => CallSite (sp + 208#64) fs r back u ∧
        Changes (spots sp [frame.zone] ++ T.moving) m u.mem ∧ T.Sound P u.mem) := by
    obtain ⟨-, y, rest, done⟩ := leave h user
    exact ⟨low, y, (((path.trans path2).trans path3).trans more).trans rest, done⟩
  obtain ⟨-, x, path4, h | h⟩ := scanAll 7 (by decide) start
  · obtain ⟨-, y, path5, h | ⟨more, h⟩⟩ := first h
    · exact go (path4.trans path5) h
    · obtain ⟨-, z, path6, h⟩ := rounds T.depth.toNat (by omega) more byte h
      exact go ((path4.trans path5).trans path6) h
  · exact go path4 h

end BtcLean.Impl.ISA.X86.CacheInsert
