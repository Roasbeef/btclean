import BtcLean.Impl.ISA.X86.BufferHead
import BtcLean.Impl.ISA.X86.GoPairs

/-!
  # Stores of 16 bytes to an object on x86-64

  The Go compiler copies an array of 32 bytes with two moves of 16 bytes. This
  module follows such a store to an object that the routine may write.

  Checked claims:
  * The object holds the two stored words, and the routine keeps its frame.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g o x y base pc fs : Word} {depth cost n : Nat} {I : Word → Prop} {start first m : Memory}
  {l E : Fields} {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags} {post : State → Prop}

/-- The routine stores two words in a row to the object and continues with its
code in place. -/
theorem Handles.pair (user : Canonical p)
    (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off off' : Nat) (next : off' = off + 8)
    (one : Avoid E [(off, 8)] n) (two : Avoid ((off, 8, x) :: E) [(off', 8)] n)
    (fits : off + 16 ≤ n)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n
        ((off', 8, y) :: (off, 8, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (o + word off) x) (o + word off') y, fs⟩ post := by
  subst next
  have filled : Filled o n m E m := ⟨fun _ _ => rfl, b.inside, b.holds⟩
  have done := (filled.store b.own.write.1 off 8 one (by omega) (read_word x _ m)).store
    b.own.write.1 (off + 8) 8 two (by omega) (read_word y _ _)
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m _ :=
    b.own.own (List.mem_singleton_self _) done.writes
  have stage := b.stage.step e (fun q one => by rw [List.mem_singleton.mp one]; exact b.mine)
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact b.own
  exact ⟨user.write (b.own.write.field off 16 fits), run _
    ⟨stage, b.own.after e.grown, b.mine, done.holds, done.inside⟩ (text.now stage.kept.frame)⟩

/-- The routine stores two words to the start of the object. -/
theorem Handles.pairBase (user : Canonical p)
    (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (one : Avoid E [(0, 8)] n)
    (two : Avoid ((0, 8, x) :: E) [(8, 8)] n) (fits : 16 ≤ n)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n
        ((8, 8, y) :: (0, 8, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable o 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m o x) (o + word 8) y, fs⟩ post := by
  have done := b.pair (pc := pc) (r := r) (f := f) (fs := fs) user text 0 8 rfl one two
    (by omega) run
  rwa [show o + word 0 = o from BitVec.add_zero _] at done

end BtcLean.Impl.ISA.X86
