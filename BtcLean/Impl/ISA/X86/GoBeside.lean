import BtcLean.Impl.ISA.X86.GoPairs

/-!
  # Shared memory next to the frame of a Go routine on x86-64

  A routine that holds a lock reads memory which other goroutines may change
  later. Its own stores go to its frame, so they do not change that memory.

  Checked claims:
  * A byte outside the frame lies outside each part of it.
  * Two words stored to the frame keep the bytes outside it.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g pc base x y a : Word}
  {depth cost : Nat} {I P : Word → Prop} {start first m m0 : Memory} {l : Fields}
  {r : Nat → Word} {f : Flags} {fs : Word} {code : Array (BitVec 8)} {post : State → Prop}

/-- A byte outside the frame lies outside each part of it. -/
theorem Kept.outside (h : Kept p H L sp g depth I start first l cost m)
    (far : L.top ≤ (a - sp).toNat) {off k : Nat} (fits : off + k ≤ L.top) :
    k ≤ (a - (sp + word off)).toNat := by
  have top := (h.frame.held.base h.frame.held.write).1
  have bound := a.isLt
  have base := sp.isLt
  dsimp only at top
  rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.toNat_sub] at far
  omega

/-- The routine stores two words in a row to its frame and continues with its
code in place. Bytes outside the frame keep their values. -/
theorem Kept.pairKeep (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off off' : Nat) (next : off' = off + 8)
    (avoid : Avoid l [(off, 16)] L.top) (fits : off + 16 ≤ L.frame)
    (far : ∀ a, P a → L.top ≤ (a - sp).toNat) (same : ∀ a, P a → m a = m0 a)
    (run : ∀ q, Kept p H L sp g depth I start first ((off', 8, y) :: (off, 8, x) :: l) cost q →
      (∀ a, P a → q a = m0 a) → Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (sp + word off) x) (sp + word off') y, fs⟩ post := by
  subst next
  have top : off + 16 ≤ L.top := by unfold Layout.top; omega
  have one := h.save (w := x) off 8 (fun q mem => ⟨h.inside q mem, fun r one => by
      obtain rfl := List.mem_singleton.mp one
      have := (avoid q mem).2 _ (.head _)
      dsimp only at this ⊢
      omega⟩) (.inl (by omega)) (read_word _ _ _)
  have two := one.save (w := y) (off + 8) 8 (fun q mem => ⟨one.inside q mem, fun r single => by
      obtain rfl := List.mem_singleton.mp single
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp only
        omega
      have := (avoid q mem).2 _ (.head _)
      dsimp only at this ⊢
      omega⟩) (.inl (by omega)) (read_word _ _ _)
  have mem : (sp + word off, 16) ∈ [(sp + word off, 16)] := List.mem_singleton_self _
  have change : Changes [(sp + word off, 16)] m
      (storeLE 8 (storeLE 8 m (sp + word off) x) (sp + word (off + 8)) y) :=
    (Changes.store (off := 0) mem (by decide) (BitVec.add_zero _).symm _ _).trans
      (.store (off := 8) mem (by decide)
        (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]) _ _)
  refine ⟨h.grant user off 16 top, run _ two (fun a one => (change a fun q inner => ?_).trans
    (same a one)) (text.now two.frame)⟩
  obtain rfl := List.mem_singleton.mp inner
  exact h.outside (far a one) top

end BtcLean.Impl.ISA.X86
