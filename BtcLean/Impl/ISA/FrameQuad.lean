import BtcLean.Impl.ISA.GoLocals

/-!
  # A hash in the frame of a routine

  Compiled Go code moves a hash of 32 bytes between places in its frame. The
  proofs keep the hash as four known words, so a move of the words is a move
  of the hash.

  Checked claims:
  * A stored byte is the low byte of its word.
  * Four equal words are 32 equal bytes.
  * The current words at a place in the frame are known words.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {A : StackArea} {sp g a b : Word}
  {cost o : Nat} {I : Word → Prop} {start first m q : Memory} {l : Fields} {w : Nat → Word}
  {area : List (Nat × Nat)}

/-- The four words of 32 bytes at offset `o` of a frame. -/
abbrev quad (o : Nat) (w : Nat → Word) : Fields :=
  [(o, 8, w 0), (o + 8, 8, w 1), (o + 16, 8, w 2), (o + 24, 8, w 3)]

/-- A stored byte is the low byte of the word. -/
theorem read_low (m : Memory) (a w : Word) : readLE (storeLE 1 m a w) a 1 = w &&& 0xff := by
  simp only [storeLE, readLE, BitVec.add_zero, Nat.mul_zero]
  bv_decide

/-- The four words at an address. -/
def words (m : Memory) (a : Word) (i : Nat) : Word := readLE m (a + word (8 * i)) 8

/-- Four equal words are 32 equal bytes. -/
theorem argument_words (same : ∀ i, i < 4 → words m a i = words q b i) :
    ShaReply.argument m a 32 = ShaReply.argument q b 32 := by
  have byte (m : Memory) (a : Word) (i j : Nat) (hj : j < 8) :
      m (a + word (8 * i + j)) = ((words m a i) >>> (8 * j)).truncate 8 := by
    have at_ : a + word (8 * i + j) = a + word (8 * i) + word j := by
      rw [BitVec.add_assoc]
      exact congrArg (a + ·) (BitVec.ofNat_add _ _)
    rw [at_, words]
    simp only [readLE, word]
    interval_cases j <;> bv_decide
  unfold ShaReply.argument
  congr 1
  funext i
  have lt : i.val < 32 := i.isLt
  have split : i.val = 8 * (i.val / 8) + i.val % 8 := (Nat.div_add_mod _ _).symm
  have left := byte m a (i.val / 8) (i.val % 8) (Nat.mod_lt _ (by decide))
  have right := byte q b (i.val / 8) (i.val % 8) (Nat.mod_lt _ (by decide))
  rw [← split] at left right
  exact congrArg UInt8.ofBitVec (left.trans ((congrArg (fun w : Word =>
    (w >>> (8 * (i.val % 8))).truncate 8) (same _ (by omega))).trans right.symm))

/-- The four known words of a frame are the words at that place. -/
theorem quad_words (holds : ∀ f ∈ quad o w, readLE m (sp + word f.1) f.2.1 = f.2.2) (i : Nat)
    (hi : i < 4) : words m (sp + word o) i = w i := by
  have at_ : sp + word o + word (8 * i) = sp + word (o + 8 * i) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  rw [words, at_]
  exact holds (o + 8 * i, 8, w i) (by interval_cases i <;> simp)

/-- The current words at a place in the frame are known words. -/
theorem _root_.BtcLean.Impl.ISA.GoLocals.known (h : GoLocals C p H A g I start first area l cost m)
    (o : Nat) (inner : o + 32 ≤ A.top) :
    GoLocals C p H A g I start first area (quad o (words m (A.sp + word o)) ++ l) cost m := by
  have at_ (i : Nat) : readLE m (A.sp + word (o + 8 * i)) 8 = words m (A.sp + word o) i := by
    rw [words, BitVec.add_assoc]
    exact congrArg (fun x => readLE m (A.sp + x) 8) (BitVec.ofNat_add _ _)
  have cases_ {q : Nat × Nat × Word} (mem : q ∈ quad o (words m (A.sp + word o)) ++ l) :
      q ∈ l ∨ ∃ i, i < 4 ∧ q = (o + 8 * i, 8, words m (A.sp + word o) i) := by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [quad, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      exacts [.inr ⟨0, by decide, rfl⟩, .inr ⟨1, by decide, rfl⟩, .inr ⟨2, by decide, rfl⟩,
        .inr ⟨3, by decide, rfl⟩]
    exact .inl mem
  refine { h with holds := fun q mem => ?_, inside := fun q mem => ?_ }
  · rcases cases_ mem with mem | ⟨i, _, rfl⟩
    exacts [h.holds q mem, at_ i]
  · rcases cases_ mem with mem | ⟨i, small, rfl⟩
    · exact h.inside q mem
    dsimp only
    omega

end BtcLean.Impl.ISA.Taproot
