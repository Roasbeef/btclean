import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # Two words stored at once in a Go frame on x86-64

  Go copies an array with 16-byte moves through a vector register. The machine
  model stores the two words one after the other.

  Checked claims:
  * After the store the frame holds both words.
  * Copied words have the bytes of the original.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g pc base x y : Word}
  {depth cost : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {r : Nat → Word} {f : Flags} {fs : Word} {code : Array (BitVec 8)} {post : State → Prop}

/-- The routine stores two words in a row and continues with its code in place. -/
theorem Kept.pair (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off off' : Nat) (next : off' = off + 8)
    (avoid : Avoid l [(off, 16)] L.top) (fits : off + 16 ≤ L.frame)
    (run : ∀ q, Kept p H L sp g depth I start first ((off', 8, y) :: (off, 8, x) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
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
  exact ⟨h.grant user off 16 top, run _ two (text.now two.frame)⟩

/-- A word that a routine has just loaded is a known word. -/
theorem Kept.peek (h : Kept p H L sp g depth I start first l cost m) (off : Nat)
    (fits : off + 8 ≤ L.top) :
    Kept p H L sp g depth I start first ((off, 8, readLE m (sp + word off) 8) :: l) cost m :=
  { h with
    holds := h.holds.cons (q := (off, 8, _)) rfl
    inside := fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fits
      exact h.inside q mem }

/-- Copied words have the bytes of the original. -/
theorem words_copied {a b : Word} {n : Nat}
    (same : ∀ i < n, readLE heap (a + word (8 * i)) 8 = readLE m (b + word (8 * i)) 8) :
    ∀ i < 8 * n, heap (a + word i) = m (b + word i) := by
  intro i lt
  have split (c : Word) : c + word i = c + word (8 * (i / 8)) + word (i % 8) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.div_add_mod]
  rw [split a, split b, ← readLE_byte heap _ le_rfl (Nat.mod_lt i (by decide)),
    ← readLE_byte m _ le_rfl (Nat.mod_lt i (by decide)), same _ (by omega)]

end BtcLean.Impl.ISA.X86
