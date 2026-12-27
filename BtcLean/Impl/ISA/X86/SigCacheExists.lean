import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.RV64.BufferKeep
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.SigCacheLinked
import BtcLean.Impl.ISA.X86.SigCacheObject
import BtcLean.Impl.ISA.X86.SigCacheTools

/-!
  # The method Exists of btcd's signature cache on x86-64

  Exists takes the lock of the cache for reading, looks the signature hash up
  and copies the entry to its frame. It releases the lock and compares the key
  and then the signature with its arguments.

  Checked claims:
  * Each block of the method reaches the next call, the next atomic addition or
    the return.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- A stack pointer above the guard does not take the unsigned JBE branch. -/
theorem above_guard {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

namespace Exists

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64SigCacheExistsBase

/-- The code of the method. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdAMD64SigCacheExists)

/-- The frame of the method and its argument slots. -/
abbrev layout : Layout := ⟨136, 88⟩

/-- The saved arguments: the cache, the signature and the key as addresses with
their lengths, and the return address. -/
abbrev saved (sc c cn k kn link : Word) : Fields :=
  [(192, 8, cn), (208, 8, k), (216, 8, kn), (184, 8, c), (176, 8, sc), (136, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn k kn : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- From its entry the method saves its arguments and comes to the addition
that counts it as a reader. -/
theorem invoke {w : Nat → Word}
    (h : Kept p H layout sp g depth I start first (Taproot.quad 144 w ++ [(136, 8, link)]) 0 s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs here (sp + word 136) g s)
    (r0 : s.regs 0 = sc) (r3 : s.regs 3 = c) (r1 : s.regs 1 = cn) (r6 : s.regs 6 = k)
    (r8 : s.regs 8 = kn) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first (Taproot.quad 144 w ++ saved sc c cn k kn link) 0
        u.mem ∧ Runs (here + 69) sp g u ∧ u.regs 0 = sc := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 128) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 136 + -8).toNat := by
    rw [show sp + word 136 + -8 = sp + word 128 by rw [word, word]; bv_decide, guard.2]
    omega
  erw [ite_eq_right (above_guard low)]
  x86_block text
  have bp : sp + word 136 - 8 = sp + word 128 := by rw [word, word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 128 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  have sp0 : sp + (word 128 + -128) = sp := by
    rw [show (word 128 + -128 : Word) = 0 by decide, add_zero_word]
  simp only [sp0, zero_add_word, BitVec.reduceAdd]
  go_put user code h text 176 8 sc r0
  go_store user code h text run 184 8 c r3
  go_store user code h text run 216 8 kn r8
  go_store user code h text run 208 8 k r6
  go_store user code h text run 192 8 cn r1
  x86_block text 69
  go_forget h (Taproot.quad 144 w ++ saved sc c cn k kn link)
  exact ⟨by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide, by simp [put],
    by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩,
    by simp [put, r0]⟩

/-- After the addition a negative count means that a writer has the lock, and
the method waits for it. -/
theorem counted (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 74) sp g s) (r0 : s.regs 0 = sc) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 101) sp g u ∧
        u.regs 0 = sc ∨
      ∃ m, Kept p H layout sp g depth I start first l cost m ∧
        Enters btcdAMD64SemacquireReadBase (here + 93) sp g m u ∧ u.regs 0 = sc + 12 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  split_ifs
  · refine ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩,
      by simp [put, r0]⟩⟩
  refine from_pc (a := here + 80) (by dsimp only; decide) ?_
  x86_block text
  simp only [run.stack]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, .inr ⟨_, h,
    ⟨⟨by dsimp only; decide, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, rfl⟩, by simp [put, r0]⟩⟩

/-- After the wait the method loads the address of the cache again. -/
theorem waited (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs (here + 93) sp g s)
    (known : (176, 8, sc) ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 101) sp g u ∧
        u.regs 0 = sc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have value : readLE s.mem (sp + 176) 8 = sc := h.holds (176, 8, sc) known
  go_step text 101 run [value]
  exact ⟨h.get user 176 8 (by decide), by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩

/-- Under the lock the method clears a local entry and calls the lookup with
the address of the hash in its argument slots. -/
theorem look (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 101) sp g s) (r0 : s.regs 0 = sc) (cache : CacheObject p H I start sc M)
    (avoid : Segwit.Avoid l [(80, 48)] layout.top) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first l cost m ∧
      Enters btcdAMD64MapAccess2Base (here + 144) sp g m u ∧ u.regs 0 = mapType ∧
      u.regs 3 = M ∧ u.regs 1 = sp + 144 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, run.low, run.high, BitVec.reduceAdd]
  refine Kept.wipe user h code 80 88 [] rfl (avoid.inner 80 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 96 104 [] rfl (avoid.inner 96 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 112 120 [] rfl (avoid.inner 112 16) (by decide) (by decide)
    fun _ h text => ?_
  have map := cache.mapNow h.frame
  x86_block text
  simp only [zero_add_word, r0, run.stack, map]
  exact ⟨user.read (cache.may 0 (by decide)), h.below user deep, by dsimp only; decide, _, .refl,
    _, h,
    ⟨⟨by dsimp only; decide, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, rfl⟩, by simp [put]; decide, by simp [put], by simp [put]⟩

end Exists

end BtcLean.Impl.ISA.X86.SigCache
