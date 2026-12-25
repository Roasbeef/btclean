import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.SegwitFields
import BtcLean.Impl.ISA.RV64.MethodLayout
import BtcLean.Impl.ISA.RV64.MethodEnters

/-!
  # The frame of a stack method between two calls on RV64

  A routine relies on its frame, its inputs and the words that it saved. This
  module follows these facts through stores, calls and returns for a frame of
  any layout. The list of known words changes from step to step.

  Checked claims:
  * The entry of a routine gives its frame.
  * A store and a call keep the other known words.
  * At the return the changes of the routine are those that its caller expects.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first`
is the one at its entry. -/
structure Kept (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, L.top⟩ g I start m
  /-- The changes since the entry. -/
  effect : GoSpent H sp (L.area sp) cost first m
  /-- The known words of the frame. -/
  holds : Holds m sp l
  /-- The known words lie in the frame. -/
  inside : ∀ q ∈ l, q.1 + q.2.1 ≤ L.top

namespace Kept

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g w x pc base ret a : Word}
  {depth d cost more off k n : Nat} {I J : Word → Prop} {start first m heap : Memory}
  {l l' : Fields} {r : Nat → Word} {code : Array (BitVec 8)}
  {post : State → Prop} {rs : List (Nat × Nat)} {s u : State}

/-- The entry of a routine. -/
theorem opening (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0) :
    Kept p H L (s.regs 2 - word L.frame) (s.regs 27) d I start s.mem [] 0 s.mem where
  frame := e.frame.callee (k := L.frame) (d := d) (top := L.top) deep
    (by unfold Layout.top; dsimp only; omega) even
  effect := .refl
  holds := nofun
  inside := nofun

/-- The stack bound is below every address that the prologue compares. -/
theorem guard (h : Kept p H L sp g depth I start first l cost m) (low : k < L.top)
    (some' : 0 < k) : (readLE m (g + 16) 8).toNat < (sp + word k).toNat ∧
      (readLE m (g + 16) 8).toNat + depth ≤ sp.toNat ∧ (sp + word k).toNat = sp.toNat + k := by
  have bound := h.frame.bound
  have top := (h.frame.held.base h.frame.held.write).1
  dsimp only at bound top
  rw [h.frame.read h.frame.guard.2.2, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The change of a listed range of the frame lies in the parts that the
routine may write. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Layout.Fits.cover (fits : L.Fits off n) :
    ∃ q ∈ L.area sp, Inside (sp + word off, n) q := by
  rcases fits with low | ⟨low, high⟩
  · exact ⟨(sp, L.frame), .head _, off, rfl, low⟩
  refine ⟨(sp + word (L.frame + 8), L.args), .tail _ (.head _), off - (L.frame + 8), ?_, ?_⟩
  · dsimp only
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low]
  unfold Layout.top at high
  dsimp only
  omega

/-- A change of listed ranges of the frame. -/
theorem step (h : Kept p H L sp g depth I start first l cost m)
    (e : GoSpent H sp (rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs L.top) (fits : ∀ r ∈ rs, L.Fits r.1 r.2) :
    Kept p H L sp g depth I start first l (cost + more) heap where
  frame := e.frame h.frame fun y mem r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.spare (fits q inner).inside y mem
  effect := h.effect.trans (e.mono fun r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact (fits q inner).cover)
  holds q mem := (e.read (h.frame.slot (h.inside q mem)) fun r one => by
    obtain ⟨r, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.clear ((avoid q mem).2 r inner).2 (h.inside q mem) (fits r inner).inside).trans
      (h.holds q mem)
  inside := h.inside

/-- Some known words are no longer needed. -/
theorem forget (h : Kept p H L sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Kept p H L sp g depth I start first l' cost m :=
  { h with
    holds := fun q mem => h.holds q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- The current memory can serve as the one at the entry. A block that starts
here then states what it changes. -/
theorem rebase (h : Kept p H L sp g depth I start first l cost m) :
    Kept p H L sp g depth I start m l 0 m :=
  { h with effect := .refl }

/-- The routine writes only its frame, so a slice is not among its changes. -/
theorem clear (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ heap a k) : Clear (L.area sp) a k := fun r mem => by
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simpa [word] using h.frame.held.apart (off := 0) source.2.2
      (show 0 + L.frame ≤ L.top by unfold Layout.top; omega)
  exact h.frame.held.apart source.2.2 (show L.frame + 8 + L.args ≤ L.top from le_rfl)

/-- One store to the frame. -/
theorem save (h : Kept p H L sp g depth I start first l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] L.top) (fits : L.Fits off k)
    (value : readLE (storeLE k m (sp + word off) w) (sp + word off) k = x) :
    Kept p H L sp g depth I start first ((off, k, x) :: l) cost
      (storeLE k m (sp + word off) w) := by
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have next := h.step (rs := [(off, k)]) (h.frame.spend fits.inside change) avoid
    (by simpa using fits)
  exact { next with
    holds := next.holds.cons (q := (off, k, x)) value
    inside := fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fits.inside
      exact h.inside q mem }

/-- An aligned part of the frame. -/
theorem lined (h : Kept p H L sp g depth I start first l cost m) (off k : Nat)
    (fits : off + k ≤ L.top) (even : off % k = 0) (divides : k ∣ 8) (some' : 0 < k) :
    (sp + word off).toNat % k = 0 := by
  have low := (h.frame.held.base h.frame.held.write).1
  have align := h.frame.aligned
  dsimp only at low align
  have sum : (sp + word off).toNat = sp.toNat + off := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [sum]
  obtain ⟨c, eq⟩ := divides
  have one : sp.toNat % k = 0 :=
    Nat.mod_eq_zero_of_dvd ((Dvd.intro c eq.symm).trans (Nat.dvd_of_mod_eq_zero align))
  rw [Nat.add_mod, one, even]
  exact Nat.zero_mod k

/-- A field of the frame can be read. -/
theorem get (h : Kept p H L sp g depth I start first l cost m) (off k : Nat)
    (fits : off + k ≤ L.top) (even : off % k = 0) (divides : k ∣ 8) (some' : 0 < k) :
    DataAccess p.readable (sp + word off) k :=
  ⟨h.lined off k fits even divides some', h.frame.held.high h.frame.held.read fits⟩

/-- A word of the frame can be read. -/
theorem load (h : Kept p H L sp g depth I start first l cost m) (off : Nat)
    (fits : off + 8 ≤ L.top) (even : off % 8 = 0) : DataAccess p.readable (sp + word off) 8 :=
  h.get off 8 fits even (by decide) (by decide)

/-- The routine stores a word and continues with its code in place. -/
theorem put (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Kept p H L sp g depth I start first ((off, k, x) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := h.save off k avoid fits.1 (value m)
  exact ⟨⟨h.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    h.frame.held.high h.frame.held.write fits.1.inside⟩, run _ next (text.now next.frame)⟩

/-- A call that writes only its argument slots, apart from the runtime. -/
theorem called (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u)
    (e : GoSpent H (u.regs 2) [(u.regs 2 + 8, n)] more u.mem heap)
    (avoid : Avoid l [(8, n)] L.top) (fits : 8 + n ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  rw [at_.run.stack, at_.mem] at e
  exact h.step (rs := [(8, n)]) (by simpa [word] using e) avoid (by simpa using .inl fits)

end Kept

end BtcLean.Impl.ISA.RV64.Method
