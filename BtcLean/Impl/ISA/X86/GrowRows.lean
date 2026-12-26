import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.GoElement
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.Served

/-!
  # runtime.growslice for a long table of slices on x86-64

  The main stack of btcd starts with room for 1,003 items. If a witness has more
  items, setStack asks growslice for a longer table. The instructions of
  growslice stay outside the proof, and this contract takes their place. The new
  capacity stays open. Go adds at least a quarter to a table of this size, and it
  never more than doubles it.

  Checked claims:
  * A routine continues after the call with a new table that starts with the old
    rows.
  * A routine can store to a new object or to a record that it may write.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The table at `new` has room for `cap` rows of 24 bytes, and it starts with the `n` rows of
the table at `old`. -/
structure Retabled (p : Permissions) (H : GoHeap) (old new : Word) (n cap : Nat)
    (m heap : Memory) : Prop where
  /-- Go adds at least a quarter, and at most it doubles the table. -/
  size : n + n / 4 ≤ cap ∧ cap ≤ 2 * n
  /-- The table is new. -/
  fresh : New p H new (24 * cap) m heap
  /-- It is aligned. -/
  lined : new.toNat % 8 = 0
  /-- The old rows. -/
  copied : ∀ i, i < 24 * n → heap (new + word i) = m (old + word i)

/-- The library serves the append of one row to a full table of `n` rows, if there is room for
the largest new table. It spills its five arguments to the frame of the caller. -/
def GrowsRows (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64GrowSliceBase btcdAMD64GrowSlice I start s →
    s.regs 3 = word (n + 1) → s.regs 1 = word n → s.regs 7 = 1 → 1003 ≤ n → n < 2 ^ 30 →
    s.regs 6 = GoElement.bytes.base →
    Mapped GoElement.bytes.base GoElement.bytes.image s.mem →
    Span p.readable GoElement.bytes.base GoElement.bytes.image.size →
    Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) (24 * n) →
    (∀ k ≤ 2 * n, H.charge (24 * k) ≤ H.room s.mem) →
    Answers lib s fun t => Back s t ∧ t.regs 3 = word (n + 1) ∧ ∃ cap, t.regs 1 = word cap ∧
      Retabled p H (s.regs 0) (t.regs 0) n cap s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge (24 * cap)) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret old : Word}
  {depth d cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {post : State → Prop}

/-- A routine appends a row to a full table. -/
theorem grow_rows (grows : GrowsRows p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (at0 : u.regs 0 = old) (size : u.regs 3 = word (n + 1) ∧ u.regs 1 = word n ∧ u.regs 7 = 1)
    (large : 1003 ≤ n) (small : n < 2 ^ 30) (type : u.regs 6 = GoElement.bytes.base)
    (source : Source p H ⟨sp, depth, L.top⟩ m old (24 * n))
    (room : ∀ k ≤ 2 * n, cost + H.charge (24 * k) ≤ H.room first)
    (avoid : Avoid l [(0, 40)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge (24 * cap)) t.mem →
      t.regs 3 = word (n + 1) → t.regs 1 = word cap →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) (24 * cap) t.mem →
      Retabled p H old (t.regs 0) n cap m t.mem → Served p lib post t) :
    Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  have same := (h.rebase.entered at_ some').same source
  refine (grows n I start u (at_.enter h.frame text deep slots canonical) size.1 size.2.1 size.2.2
    large small type (desc.now (at_.frame h.frame some')) desc.1 (h.passes at_ deep slots source)
    fun k le => by
      have := room k le
      have := h.effect.grown.room
      have := hidden.grown.room
      omega).run fun t ⟨back, t3, cap, t1, new, effect⟩ => ?_
  exact next t cap (at_.back back) (h.called at_ some' effect avoid fits) t3 t1
    (new.fresh.owned (at_.frame h.frame some'))
    { new with
      fresh := new.fresh.before hidden.grown
      copied := fun i lt => (new.copied i lt).trans (same i lt) }

/-- A store of the routine to an object that is new, or that it may write. -/
theorem Stage.put {rs : List (Word × Nat)} {o a x base pc fs : Word} {size : Nat}
    {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags} {post : State → Prop}
    (user : Canonical p) (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (place : (∀ i, i < size → ¬H.live first (o + word i)) ∨ (o, size) ∈ rs) (j k : Nat)
    (at_ : a = o + word j) (fits : j + k ≤ size)
    (run : ∀ q, q = storeLE k m a x → Stage p H L rs sp g depth I start first l cost q →
      GoEffect p writerAssert H sp [(o, size)] 0 m q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a x, fs⟩ post := by
  rcases place with free | listed
  · subst at_
    have writes : Changes [(o, size)] m (storeLE k m (o + word j) x) :=
      .store (List.mem_singleton_self _) fits rfl _ _
    have effect := own.own (C := writerAssert) (List.mem_singleton_self _) writes
    have kept := (b.widen (qs := (o, size) :: rs) fun r mem => .tail _ mem).step effect
      (fun q one => by rw [List.mem_singleton.mp one]; exact .head _)
      fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
    exact ⟨user.write (own.write.field _ _ fits), run _ rfl ⟨kept.kept, b.effect.fresh free writes⟩
      effect (text.now kept.kept.frame)⟩
  · exact b.store user text own listed j k at_ fits run

end BtcLean.Impl.ISA.X86
