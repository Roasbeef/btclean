import BtcLean.Impl.ISA.X86.GoBeside
import BtcLean.Impl.ISA.X86.SigCacheExists

/-!
  # The entry that Exists reads from btcd's signature cache on x86-64

  The lookup returns the address of a value in the map. Exists copies the value
  to a local entry and then copies that entry once more, because the compiler
  keeps the result of the lookup apart from the variable.

  Checked claims:
  * The copies hold the six words of the value at the time of the lookup.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- Six known words. -/
abbrev six (o : Nat) (x : Nat → Word) : Fields :=
  [(o, 8, x 0), (o + 8, 8, x 1), (o + 16, 8, x 2), (o + 24, 8, x 3), (o + 32, 8, x 4),
    (o + 40, 8, x 5)]

/-- The six words of the value at `e`. -/
abbrev valueWords (m : Memory) (e : Word) (i : Nat) : Word := readLE m (e + word (8 * i)) 8

/-- The bytes of the value at `e`. -/
def Near (e a : Word) : Prop := (a - e).toNat < 48

/-- The bytes of a value that lies outside the `n` bytes at `sp` lie outside
them. -/
theorem Near.far {n : Nat} {e sp : Word} (far : ∀ i, i < 48 → n ≤ (e + word i - sp).toNat)
    (a : Word) (near : Near e a) : n ≤ (a - sp).toNat := by
  have one := far _ near
  rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    at one

/-- Memory that keeps the bytes of a readable value has the same words of
it. -/
theorem Near.read {p : Permissions} {e : Word} {q m : Memory} (same : ∀ a, Near e a → q a = m a)
    (span : Span p.readable e 48) (off : Nat) (fits : off + 8 ≤ 48) :
    readLE q (e + word off) 8 = readLE m (e + word off) 8 := by
  have low := span.1
  refine BtcLean.Impl.ISA.Taproot.read_kept same ⟨(span.field off 8 fits).1, fun i hi => ?_⟩
  have bound := e.isLt
  unfold Near
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  omega

namespace Exists

variable {p : Permissions} {H : GoHeap} {sp g sc : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- After the lookup the method copies the value to the offset 80 of its
frame, then to the offset 32, and comes to the addition that ends its read. -/
theorem fetch (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs (here + 144) sp g s)
    (read : Span p.readable (s.regs 0) 48)
    (far : ∀ i, i < 48 → layout.top ≤ (s.regs 0 + word i - sp).toNat)
    (avoid : Avoid l [(32, 96)] layout.top) (known : (176, 8, sc) ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first
        (six 32 (valueWords s.mem (s.regs 0)) ++ six 80 (valueWords s.mem (s.regs 0)) ++ l)
        cost u.mem ∧ Runs (here + 224) sp g u ∧ u.regs 0 = sc ∧ u.regs 3 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  generalize e0 : s.regs 0 = e at read far
  have farP := Near.far far
  have w0 : readLE s.mem e 8 = valueWords s.mem e 0 := by simp [valueWords, word]
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, e0, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceAdd]
  have may (off : Nat) (fits : off + 16 ≤ 48) : UserSpan p.readable (e + BitVec.ofNat 64 off) 16 :=
    user.read (read.field off 16 fits)
  refine ⟨by simpa using may 0 (by decide), ?_⟩
  rw [w0, show readLE s.mem (e + 8) 8 = valueWords s.mem e 1 from rfl]
  refine Kept.pairKeep (P := Near e) (m0 := s.mem) user h code 80 88 rfl (avoid.inner 80 16)
    (by decide) farP (fun _ _ => rfl) fun q h same text => ?_
  x86_block text
  simp only [zero_add_word, e0, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  have r16 : readLE q (e + 16) 8 = valueWords s.mem e 2 := Near.read same read 16 (by decide)
  have r24 : readLE q (e + 24#64) 8 = valueWords s.mem e 3 := Near.read same read 24 (by decide)
  rw [r16, r24]
  refine ⟨may 16 (by decide), ?_⟩
  refine Kept.pairKeep (P := Near e) (m0 := s.mem) user h code 96 104 rfl
    (.cons (of_decide_eq_true rfl) (.cons (of_decide_eq_true rfl) (avoid.inner 96 16)))
    (by decide) farP same fun q h same text => ?_
  x86_block text
  simp only [zero_add_word, e0, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  have r32 : readLE q (e + 32) 8 = valueWords s.mem e 4 := Near.read same read 32 (by decide)
  have r40 : readLE q (e + 40#64) 8 = valueWords s.mem e 5 := Near.read same read 40 (by decide)
  rw [r32, r40]
  refine ⟨may 32 (by decide), ?_⟩
  refine Kept.pair user h code 112 120 rfl
    (.cons (of_decide_eq_true rfl) (.cons (of_decide_eq_true rfl) (.cons (of_decide_eq_true rfl)
      (.cons (of_decide_eq_true rfl) (avoid.inner 112 16))))) (by decide) fun q h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceAdd, known% h 80 8 (valueWords s.mem e 0),
    (show readLE _ (sp + 88#64) 8 = valueWords s.mem e 1 from h.holds (88, 8, _) (by field_mem))]
  refine ⟨h.get user 80 16 (by decide), ?_⟩
  refine Kept.pair user h code 32 40 rfl (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 32 16) (by decide) fun q h text => ?_
  x86_block text
  simp only [zero_add_word, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd,
    (show readLE _ (sp + 96#64) 8 = valueWords s.mem e 2 from h.holds (96, 8, _) (by field_mem)),
    (show readLE _ (sp + 104#64) 8 = valueWords s.mem e 3 from h.holds (104, 8, _) (by field_mem))]
  refine ⟨h.get user 96 16 (by decide), ?_⟩
  refine Kept.pair user h code 48 56 rfl (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 48 16) (by decide) fun q h text => ?_
  x86_block text
  simp only [zero_add_word, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd,
    (show readLE _ (sp + 112#64) 8 = valueWords s.mem e 4 from h.holds (112, 8, _) (by field_mem)),
    (show readLE _ (sp + 120#64) 8 = valueWords s.mem e 5 from h.holds (120, 8, _) (by field_mem))]
  refine ⟨h.get user 112 16 (by decide), ?_⟩
  refine Kept.pair user h code 64 72 rfl (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 64 16) (by decide) fun q h text => ?_
  have k176 : readLE q (sp + 176) 8 = sc := h.holds (176, 8, sc) (by simp [known])
  x86_block text 224
  simp only [zero_add_word, run.stack, k176]
  have h := Kept.forget (l' := six 32 (valueWords s.mem e) ++ six 80 (valueWords s.mem e) ++ l) h
    fun q mem => by
      simp only [six, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
      tauto
  exact ⟨h.get user 176 8 (by decide), by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩,
    by simp [put], by simp [put]⟩

end Exists

end BtcLean.Impl.ISA.X86.SigCache
