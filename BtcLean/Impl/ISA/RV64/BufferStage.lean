import BtcLean.Impl.ISA.RV64.MethodTactic
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The frame of a method of bytes.Buffer on RV64

  A method of bytes.Buffer writes its frame, the buffer and the slice behind
  it. Its caller also relies on the runtime's cache of type assertions. This
  module follows the frame of such a method from the entry to the return.

  Checked claims:
  * The known words survive a store to another word, a write to an object and
    the call of a function that spares them.
  * At the return the caller sees changes only in the listed objects and in the
    argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Buffer

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first` is
the one at its entry, and the routine may also write the ranges `rs`. -/
structure Stage (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat)) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat)
    (m : Memory) : Prop where
  /-- The frame and its known words. -/
  kept : Kept p H L sp g depth I start m l 0 m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (rs ++ L.area sp) cost first m

namespace Stage

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g o a w x base pc ret link src : Word} {depth d cost more n k : Nat} {I J : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {s u : State} {code : Array (BitVec 8)}
  {r : Nat → Word} {post : State → Prop}

/-- Some known words are no longer needed. -/
theorem forget (b : Stage p H L rs sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Stage p H L rs sp g depth I start first l' cost m := ⟨b.kept.forget sub, b.effect⟩

/-- A higher bound for the cost. -/
theorem weaken (b : Stage p H L rs sp g depth I start first l cost m) (le : cost ≤ more) :
    Stage p H L rs sp g depth I start first l more m := ⟨b.kept, b.effect.weaken le⟩

/-- The current memory can serve as the one at the entry. -/
theorem rebase (b : Stage p H L rs sp g depth I start first l cost m) :
    Stage p H L rs sp g depth I start m l 0 m := ⟨b.kept, .refl⟩

/-- The steps before a rebase and those after it. -/
theorem join (b : Stage p H L rs sp g depth I start first l cost m)
    (c : Stage p H L rs sp g depth I start m l' more heap) :
    Stage p H L rs sp g depth I start first l' (cost + more) heap :=
  ⟨c.kept, b.effect.trans c.effect⟩

/-- The routine may write more objects than it does. -/
theorem widen (b : Stage p H L rs sp g depth I start first l cost m) (sub : ∀ r ∈ rs, r ∈ qs) :
    Stage p H L qs sp g depth I start first l cost m where
  kept := b.kept
  effect := b.effect.mono fun r mem => ⟨r, List.mem_append.mpr
    ((List.mem_append.mp mem).imp_left (sub r)), .refl r⟩

/-- A store to the frame. -/
theorem stored (b : Stage p H L rs sp g depth I start first l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] L.top) (fits : L.Fits off k)
    (value : readLE (storeLE k m (sp + word off) w) (sp + word off) k = x) :
    Stage p H L rs sp g depth I start first ((off, k, x) :: l) cost
      (storeLE k m (sp + word off) w) := by
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  obtain ⟨q, one, inner⟩ := fits.cover (sp := sp)
  exact ⟨(b.kept.save off k avoid fits value).rebase, b.effect.trans
    (b.kept.frame.own fits.inside ⟨q, List.mem_append_right _ one, inner⟩ change)⟩

/-- The routine stores a word and continues with its code in place. -/
theorem put (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Stage p H L rs sp g depth I start first ((off, k, x) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := b.stored off k avoid fits.1 (value m)
  exact ⟨⟨b.kept.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    b.kept.frame.held.high b.kept.frame.held.write fits.1.inside⟩,
    run _ next (text.now next.kept.frame)⟩

/-- The routine stores a value that it does not need again. -/
theorem lose (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (run : ∀ q, Stage p H L rs sp g depth I start first l cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := (b.stored (w := w) off k avoid fits.1 rfl).forget fun q mem => .tail _ mem
  exact ⟨⟨b.kept.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    b.kept.frame.held.high b.kept.frame.held.write fits.1.inside⟩,
    run _ next (text.now next.kept.frame)⟩

/-- The prologue stores the return address in the first word of the frame. -/
theorem saveLink (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (run : ∀ q, Stage p H L rs sp g depth I start first ((0, 8, link) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp link⟩ post := by
  have next := b.put (pc := pc) (r := r) (w := link) text 0 8 (x := link) avoid
    ⟨.inl (by omega), rfl, by decide, by decide⟩ (fun q => Method.read_word _ _ q) run
  rwa [show sp + word 0 = sp from BitVec.add_zero sp] at next

/-- Steps that change objects which the routine may write, and the `n` bytes
after the saved link. -/
theorem change (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp (qs ++ [(sp + word 8, n)]) more m heap)
    (sub : ∀ q ∈ qs, q ∈ rs) (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m)
    (avoid : Avoid l [(8, n)] L.top) (fits : 8 + n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + more) heap := by
  have low : 8 + n ≤ L.top := by unfold Layout.top; omega
  have place {q : Word × Nat} (mem : q ∈ qs ++ [(sp + word 8, n)]) :
      GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m ∨ q = (sp + word 8, n) :=
    (List.mem_append.mp mem).imp (own q) List.mem_singleton.mp
  refine ⟨⟨b.kept.frame.after e fun x mine q mem => ?_, .refl, fun q mem => ?_, b.kept.inside⟩,
    b.effect.trans (e.mono fun q mem => ?_)⟩
  · rcases place mem with own | rfl
    · exact own.apart x mine
    exact b.kept.frame.spare low x mine
  · refine (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one => ?_).trans
      (b.kept.holds q mem)
    rcases place one with own | rfl
    · exact (own.frame b.kept.frame (b.kept.inside q mem)).flip
    exact b.kept.frame.clear ((avoid q mem).2 _ (.head _)).2 (b.kept.inside q mem) low
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ (sub q mem), .refl q⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨(sp, L.frame), List.mem_append_right _ (.head _), 8, rfl, fits⟩

/-- The changes of a callee as its caller sees them. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Enters.seen (at_ : Enters base ret sp g m u)
    (e : GoEffect p writerAssert H (u.regs 2) (qs ++ [(u.regs 2 + 8, n)]) more u.mem heap) :
    GoEffect p writerAssert H sp (qs ++ [(sp + word 8, n)]) more m heap := by
  rwa [at_.run.stack, at_.mem] at e

/-- Steps that change only objects which the routine may write. -/
theorem step (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp qs more m heap) (sub : ∀ q ∈ qs, q ∈ rs)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m) :
    Stage p H L rs sp g depth I start first l (cost + more) heap where
  kept := {
    frame := b.kept.frame.after e fun x mine q mem => (own q mem).apart x mine
    effect := .refl
    holds := fun q mem => (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one =>
      ((own r one).frame b.kept.frame (b.kept.inside q mem)).flip).trans (b.kept.holds q mem)
    inside := b.kept.inside }
  effect := b.effect.trans (e.mono fun q mem => ⟨q, List.mem_append_left _ (sub q mem), .refl q⟩)

/-- A write to an object that was free at the entry. -/
theorem object (b : Stage p H L rs sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m) (free : ∀ i, i < n → ¬H.live first (o + word i))
    (writes : Changes [(o, n)] m heap) : Stage p H L rs sp g depth I start first l cost heap where
  kept := ((b.widen (qs := (o, n) :: rs) fun _ mem => .tail _ mem).step
    (own.own (List.mem_singleton_self _) writes)
    (fun q one => by rw [List.mem_singleton.mp one]; exact .head _)
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own).kept
  effect := b.effect.fresh free writes

/-- The routine stores a value to an object and continues with its code in
place. -/
theorem store (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m)
    (mem : (o, n) ∈ rs) (j k : Nat) (at_ : a = o + word j) (fits : j + k ≤ n)
    (lined : a.toNat % k = 0)
    (run : ∀ q, q = storeLE k m a w → Stage p H L rs sp g depth I start first l cost q →
      GoEffect p writerAssert H sp [(o, n)] 0 m q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a k ∧ CheckedArrives p ⟨pc, r, storeLE k m a w⟩ post := by
  subst at_
  have writes : Changes [(o, n)] m (storeLE k m (o + word j) w) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m (storeLE k m (o + word j) w) :=
    own.own (List.mem_singleton_self _) writes
  have next := b.step e (fun q one => by rwa [List.mem_singleton.mp one])
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨⟨lined, own.write.field _ _ fits⟩, run _ rfl next e (text.now next.kept.frame)⟩

/-- A slice that the routine does not write keeps its bytes. -/
theorem same (b : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) (clear : Clear rs src n) :
    ∀ i, i < n → m (src + word i) = first (src + word i) := fun i hi =>
  b.effect.kept _ (source.2.1.2 i hi) fun r mem => (List.mem_append.mp mem).elim
    (clear r · i hi) (b.kept.clear source r · i hi)

/-- Such a slice stays in use. -/
theorem source (b : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) :
    Source p H ⟨sp, depth, L.top⟩ m src n :=
  ⟨source.1, source.2.1.mono fun _ s => s.grown b.effect.grown, source.2.2⟩

/-- The changes of the routine as its caller sees them. -/
theorem finish (e : GoEnter p H depth (8 + L.args) base code J start s)
    (b : Stage p H L rs (s.regs 2 - word L.frame) g d I first s.mem l cost m)
    (deep : L.frame ≤ depth) :
    GoEffect p writerAssert H (s.regs 2) (rs ++ [(s.regs 2 + 8, L.args)]) cost s.mem m := by
  refine e.frame.lift (k := L.frame) (by dsimp only; omega) b.effect fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_left _ mem, .refl q⟩
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (.head _), ?_⟩
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact .refl _

/-- The frame of a routine from its entry to its return. -/
theorem place (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0) :
    ∃ sp, s.regs 2 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 27) s ∧
      Stage p H L rs sp (s.regs 27) d I start s.mem [] 0 s.mem ∧
      ∀ {l : Fields} {cost : Nat} {t : State},
        Stage p H L rs sp (s.regs 27) d I start s.mem l cost t.mem →
        Runs (s.regs 1) (sp + word L.frame) (s.regs 27) t →
        Back s t ∧ GoEffect p writerAssert H (s.regs 2) (rs ++ [(s.regs 2 + 8, L.args)]) cost
          s.mem t.mem := by
  have top : s.regs 2 - word L.frame + word L.frame = s.regs 2 := BitVec.sub_add_cancel _ _
  refine ⟨s.regs 2 - word L.frame, rfl, by rw [top]; exact ⟨e.pc, rfl, rfl⟩,
    ⟨.opening e deep even, .refl⟩, fun b run => ⟨?_, b.finish e (by omega)⟩⟩
  exact ⟨run.pc, run.stack.trans top, run.thread⟩

end Stage

/-- `slot% b off k x` is the fact that a load of `k` bytes at the offset `off`
of the frame gives the known word `x`. -/
macro (name := slotWord) "slot% " b:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Kept.holds (Stage.kept $b) ($off, $k, $x)
    (by field_mem))

/-- `desk_put code b text off x value` continues after a store of 8 bytes to the
offset `off` of the frame. The word there reads back as `x`. -/
macro (name := deskPut) "desk_put " code:ident b:ident text:ident off:num x:term:max
    value:term:max : tactic =>
  `(tactic| (
    refine Stage.put $b $code $off 8 (x := $x) (of_decide_eq_true rfl) (by decide)
      (fun q => Eq.trans (Method.read_word _ _ q) $value) fun _ $b $text => ?_))

/-- `desk_lose code b text off k` continues after a store of `k` bytes to the
offset `off` of the frame. The routine does not need the value again. -/
macro (name := deskLose) "desk_lose " code:ident b:ident text:ident off:num k:num : tactic =>
  `(tactic| (
    refine Stage.lose $b $code $off $k (of_decide_eq_true rfl) (by decide)
      fun _ $b $text => ?_))

/-- `desk_forget b l` keeps only the known words `l`. -/
macro (name := deskForget) "desk_forget " b:ident l:term:max : tactic =>
  `(tactic| (
    have $b := Stage.forget (l' := $l) $b (by
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _)))

/-- `desk_open code b text run F K back` runs the prologue of a routine with a
frame of `F` bytes that compares the address `K` of its frame with the stack
bound. The fact `back` gives the return address. -/
macro (name := deskOpen) "desk_open " code:ident b:ident text:ident run:ident F:num K:num
    back:ident : tactic =>
  `(tactic| (
    have low := (Kept.guard (k := $K) (Stage.kept $b) (by decide) (by decide)).1
    rv_step $text:ident $run:ident [Runs.thread $run]
    refine ⟨⟨(GoFrame.guard (Kept.frame (Stage.kept $b))).1,
      (GoFrame.guard (Kept.frame (Stage.kept $b))).2.1⟩, ?_⟩
    have pass : decide ((readLE _ (_ + 16) 8).toNat < (_ + word $K : Word).toNat) = true :=
      decide_eq_true low
    erw [ite_eq_left pass]
    clear low pass
    have down : (word $F + -$F : Word) = 0 := by decide
    rv_step $text:ident $run:ident [$back:term, down]
    refine Stage.saveLink $b $code (of_decide_eq_true rfl) (by decide) fun _ $b $text => ?_
    rv_step $text:ident $run:ident [$back:term, down]
    refine Stage.saveLink (Stage.forget (l' := []) $b nofun) $code (of_decide_eq_true rfl)
      (by decide) fun _ $b $text => ?_
    clear down))

end BtcLean.Impl.ISA.RV64.Buffer
