import BtcLean.Impl.ISA.SegwitFields
import BtcLean.Impl.ISA.X86.GoLayout
import BtcLean.Impl.ISA.X86.GoPush

/-!
  # A Go routine between two calls on x86-64

  A routine relies on its frame, its inputs and the words that it saved. This
  module follows these facts through stores, calls and returns for a frame of
  any layout. The list of known words changes from step to step.

  Checked claims:
  * The entry of a routine gives its frame, and the return address is a known
    word of it.
  * A store, a call and a write to a new object keep the other known words.
  * At the return the changes of the routine are those that its caller expects.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first`
is the one at its entry. -/
structure Kept (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, L.top⟩ g I start m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (L.area sp) cost first m
  /-- The known words of the frame. -/
  holds : Holds m sp l
  /-- The known words lie in the frame. -/
  inside : ∀ q ∈ l, q.1 + q.2.1 ≤ L.top

namespace Kept

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g w x pc base ret b : Word}
  {depth d cost more off k n : Nat} {I J : Word → Prop} {start first m heap : Memory}
  {l l' : Fields} {r : Nat → Word} {f : Flags} {fs : Word} {code : Array (BitVec 8)}
  {post : State → Prop} {rs : List (Nat × Nat)} {s t u : State}

/-- The entry of a routine. The return address is the first known word. -/
theorem opening (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0) :
    Kept p H L (s.regs 4 - word L.frame) (s.regs 14) d I start s.mem
      [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 s.mem where
  frame := e.frame.callee (k := L.frame) (d := d) (top := L.top) deep
    (by unfold Layout.top; dsimp only; omega) even
  effect := .refl
  holds q mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact congrArg (readLE s.mem · 8) (BitVec.sub_add_cancel _ _)
  inside q mem := by
    obtain rfl := List.mem_singleton.mp mem
    unfold Layout.top
    dsimp only
    omega

/-- The stack pointer of a routine lies as far above the limit as its callees
need. -/
theorem guard (h : Kept p H L sp g depth I start first l cost m) (low : k < L.top) :
    (readLE m (g + 16) 8).toNat + depth ≤ sp.toNat ∧ (sp + word k).toNat = sp.toNat + k := by
  have bound := h.frame.bound
  have top := (h.frame.held.base h.frame.held.write).1
  dsimp only at bound top
  rw [h.frame.read h.frame.guard.2.2]
  refine ⟨bound, ?_⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An effect on listed ranges of the frame. -/
theorem step (h : Kept p H L sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp (rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs L.top) (fits : ∀ r ∈ rs, L.Fits r.1 r.2) :
    Kept p H L sp g depth I start first l (cost + more) heap where
  frame := h.frame.after e fun y mem r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.spare (fits q inner).inside y mem
  effect := h.effect.trans (e.mono fun r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    rcases fits q inner with low | ⟨low, high⟩
    · exact ⟨(sp, L.frame), .head _, q.1, rfl, low⟩
    refine ⟨(sp + word (L.frame + 8), L.args), .tail _ (.head _), q.1 - (L.frame + 8), ?_, ?_⟩
    · dsimp only
      rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low]
    unfold Layout.top at high
    dsimp only
    omega)
  holds q mem := (e.read (h.frame.slot (h.inside q mem)) fun r one => by
    obtain ⟨r, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.clear ((avoid q mem).2 r inner).2 (h.inside q mem) (fits r inner).inside).trans
      (h.holds q mem)
  inside := h.inside

/-- A write to an object that was free at the start. -/
theorem object {o : Word} (h : Kept p H L sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m) (free : ∀ i, i < n → ¬H.live first (o + word i))
    (writes : Changes [(o, n)] m heap) : Kept p H L sp g depth I start first l cost heap := by
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m heap :=
    own.own (List.mem_singleton_self _) writes
  exact {
    frame := h.frame.after e fun y mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.apart y mem
    effect := h.effect.fresh free writes
    holds := fun q mem => (e.read (h.frame.slot (h.inside q mem))
      (.single (own.frame h.frame (h.inside q mem)).flip)).trans (h.holds q mem)
    inside := h.inside }

/-- Some known words are no longer needed. -/
theorem forget (h : Kept p H L sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Kept p H L sp g depth I start first l' cost m :=
  { h with
    holds := fun q mem => h.holds q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- A higher bound for the cost. -/
theorem weaken (h : Kept p H L sp g depth I start first l cost m) (le : cost ≤ more) :
    Kept p H L sp g depth I start first l more m :=
  { h with effect := h.effect.weaken le }

/-- The current memory can serve as the one at the entry. A block that starts
here then states what it changes. -/
theorem rebase (h : Kept p H L sp g depth I start first l cost m) :
    Kept p H L sp g depth I start m l 0 m :=
  { h with effect := .refl }

/-- The changes before a block and those of the block. -/
theorem join (h : Kept p H L sp g depth I start first l cost m)
    (k : Kept p H L sp g depth I start m l' more heap) :
    Kept p H L sp g depth I start first l' (cost + more) heap :=
  { k with effect := h.effect.trans k.effect }

/-- The routine never writes to a slice that its caller or an earlier step
handed to it. -/
theorem same {src : Word} (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) :
    ∀ i, i < n → m (src + word i) = first (src + word i) := fun i hi =>
  h.effect.kept _ (source.2.1.2 i hi) fun r mem => by
    have off := source.2.2.2 i hi
    simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.frame.held.off_base off (show L.frame ≤ L.top by unfold Layout.top; omega)
    exact h.frame.held.off_high off (show L.frame + 8 + L.args ≤ L.top from le_rfl)

/-- Such a slice stays in use. -/
theorem source {src : Word} (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) :
    Source p H ⟨sp, depth, L.top⟩ m src n :=
  ⟨source.1, source.2.1.mono fun _ s => s.grown h.effect.grown, source.2.2⟩

/-- One store to the frame. -/
theorem save (h : Kept p H L sp g depth I start first l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] L.top) (fits : L.Fits off k)
    (value : readLE (storeLE k m (sp + word off) w) (sp + word off) k = x) :
    Kept p H L sp g depth I start first ((off, k, x) :: l) cost
      (storeLE k m (sp + word off) w) := by
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, k)]) fits.inside
    ⟨_, List.mem_singleton_self _, .refl _⟩ change
  have next := h.step (rs := [(off, k)]) e avoid (by simpa using fits)
  exact { next with
    holds := next.holds.cons (q := (off, k, x)) value
    inside := fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fits.inside
      exact h.inside q mem }

/-- A field of the frame can be read. -/
theorem get (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m) (off k : Nat)
    (fits : off + k ≤ L.top) : UserSpan p.readable (sp + word off) k :=
  user.read (h.frame.held.high h.frame.held.read fits)

/-- A field of the frame can be written. -/
theorem grant (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (off k : Nat) (fits : off + k ≤ L.top) : UserSpan p.writable (sp + word off) k :=
  user.write (h.frame.held.high h.frame.held.write fits)

/-- The routine stores a word and continues with its code in place. -/
theorem put (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Kept p H L sp g depth I start first ((off, k, x) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post := by
  have next := h.save off k avoid fits (value m)
  exact ⟨h.grant user off k fits.inside, run _ next (text.now next.frame)⟩

/-- The routine stores 16 bytes that hold no known word. -/
theorem blank {w' : Word} (user : Canonical p)
    (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off off' : Nat) (next : off' = off + 8)
    (avoid : Avoid l [(off, 16)] L.top) (fits : off + 16 ≤ L.frame)
    (run : ∀ q, Kept p H L sp g depth I start first l cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (sp + word off) w) (sp + word off') w', fs⟩ post := by
  subst next
  have inner : off + 16 ≤ L.top := by unfold Layout.top; omega
  have mem : (sp + word off, 16) ∈ [(sp + word off, 16)] := List.mem_singleton_self _
  have change : Changes [(sp + word off, 16)] m
      (storeLE 8 (storeLE 8 m (sp + word off) w) (sp + word (off + 8)) w') :=
    (Changes.store (off := 0) mem (by decide) (BitVec.add_zero _).symm _ _).trans
      (.store (off := 8) mem (by decide)
        (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]) _ _)
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, 16)]) inner
    ⟨_, mem, .refl _⟩ change
  have after := h.step (rs := [(off, 16)]) e avoid (by simpa using .inl fits)
  exact ⟨h.grant user off 16 inner, run _ after (text.now after.frame)⟩

/-- The word below the frame can be written. A CALL stores the return address
there. -/
theorem below (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (deep : 8 ≤ depth) : UserSpan p.writable (sp - 8) 8 :=
  user.write (h.frame.held.low (k := 8) (n := 8) h.frame.held.write deep (by dsimp only; omega))

/-- A call that writes only the first bytes of the frame, apart from the
runtime. -/
theorem called (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4 + 8, n)] more u.mem heap)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  have e := at_.effect (qs := [(sp, n)]) h.frame deep e fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
  refine h.step (rs := [(0, n)]) ?_ avoid (by simpa using .inl ((Nat.zero_add n).trans_le fits))
  simpa [word] using e

/-- A checked path that writes only listed ranges of the frame and the unused
stack below it. -/
theorem wrote {ws : List (Word × Nat)} (h : Kept p H L sp g depth I start first l cost m)
    (writes : Changes ws m heap) (deep : k ≤ depth)
    (cover : ∀ w ∈ ws, Inside w (sp - word k, k) ∨ ∃ r ∈ rs, Inside w (sp + word r.1, r.2))
    (avoid : Avoid l rs L.top) (fits : ∀ r ∈ rs, L.Fits r.1 r.2) :
    Kept p H L sp g depth I start first l cost heap := by
  have e : GoEffect p writerAssert H (sp - word k) ws 0 m heap :=
    .changes writes fun x mine w mem => by
      have off := h.frame.held.records x mine
      rcases cover w mem with low | ⟨r, inner, high⟩
      · exact low.outside (h.frame.held.off_low (n := k) off deep (by omega))
      exact high.outside (h.frame.held.off_high off (fits r inner).inside)
  have lifted := h.frame.lift (qs := rs.map fun r => (sp + word r.1, r.2)) deep e fun w mem =>
    (cover w mem).imp_right fun ⟨r, inner, high⟩ => ⟨_, List.mem_map_of_mem inner, high⟩
  exact h.step lifted avoid fits

/-- The changes of the routine as its caller sees them. -/
theorem close (e : GoEnter p H depth (8 + L.args) base code J start s)
    (h : Kept p H L (s.regs 4 - word L.frame) g d I first s.mem l cost m)
    (deep : L.frame ≤ depth) :
    GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, L.args)] cost s.mem m := by
  refine e.frame.lift (k := L.frame) deep h.effect fun r mem => ?_
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact .refl _

end Kept

end BtcLean.Impl.ISA.X86
