import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.RV64.BufferKeep
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.SigCacheLinked
import BtcLean.Impl.ISA.X86.SigCacheObject
import BtcLean.Impl.ISA.X86.SigCacheTools

/-!
  # The method Add of btcd's signature cache on x86-64, up to the full map

  Add takes the lock of the cache for writing and defers its release. A cache
  for no entry stays empty. If the map is full, Add starts an iteration over
  it to find an old key.

  Checked claims:
  * Each block of the method reaches the next call or the end of the method.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64SigCacheAddBase

/-- The code of the method. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdAMD64SigCacheAdd)

/-- The frame of the method and its argument slots. -/
abbrev layout : Layout := ⟨248, 88⟩

/-- The saved arguments: the cache, the slices of the signature and the key,
and the return address. -/
abbrev saved (sc c cn cc k kn kc link : Word) : Fields :=
  [(288, 8, sc), (296, 8, c), (304, 8, cn), (312, 8, cc), (320, 8, k), (328, 8, kn), (336, 8, kc),
    (248, 8, link)]

/-- The closure of the deferred function with the address of the closure. -/
abbrev armed (sp sc : Word) : Fields :=
  [(216, 8, btcdAMD64SigCacheAddDeferBase), (224, 8, sc), (232, 8, sp + 216)]

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn cc k kn kc : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {w : Nat → Word}
  {s : State}

/-- From its entry the method saves its arguments and calls the lock. -/
theorem invoke (h : Kept p H layout sp g depth I start first (quad 256 w ++ [(248, 8, link)]) 0
      s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 248) g s) (r0 : s.regs 0 = sc) (r3 : s.regs 3 = c)
    (r1 : s.regs 1 = cn) (r7 : s.regs 7 = cc) (r6 : s.regs 6 = k) (r8 : s.regs 8 = kn)
    (r9 : s.regs 9 = kc) (cache : CacheObject p H I start sc M) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (quad 256 w ++ saved sc c cn cc k kn kc link) 0 m ∧
      Enters btcdAMD64RWMutexLockBase (here + 104) sp g m u ∧ u.regs 0 = sc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code h text run 248 240 120 (quad 256 w ++ [(248, 8, link)])
  go_spill user code h text 232 8
  go_store user code h text run 288 8 sc r0
  go_store user code h text run 336 8 kc r9
  go_store user code h text run 328 8 kn r8
  go_store user code h text run 320 8 k r6
  go_store user code h text run 312 8 cc r7
  go_store user code h text run 304 8 cn r1
  go_store user code h text run 296 8 c r3
  go_step text run []
  go_spill user code h text 63 1
  go_step text run [r0]
  go_forget h (quad 256 w ++ saved sc c cn cc k kn kc link)
  have lock : UserSpan p.readable sc 1 := by
    simpa using user.read (cache.lock.field 0 1 (by decide))
  exact ⟨lock, h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, rfl⟩, by simp [put, r0]⟩

/-- Under the lock the method stores the closure of the deferred function. It
goes to its end if the cache holds no entry, to the assignment if the map has
room, and otherwise starts an iteration. -/
theorem locked (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 104) sp g s) (known : (288, 8, sc) ∈ l)
    (flag : Segwit.Avoid l [(63, 1)] layout.top) (frees : Segwit.Avoid l [(112, 128)] layout.top)
    (cache : CacheObject p H I start sc M) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first (armed sp sc ++ l) cost u.mem ∧
        (Runs (here + 528) sp g u ∧ u.regs 2 = sp + 216 ∨
          Runs (here + 316) sp g u ∧ u.regs 1 = sc) ∨
      ∃ m, Kept p H layout sp g depth I start first (armed sp sc ++ l) cost m ∧
        Enters btcdAMD64MapIterStartBase (here + 246) sp g m u ∧ u.regs 0 = mapType ∧
        u.regs 3 = M ∧ u.regs 1 = sp + 112 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine Kept.put user h code 216 8 (x := btcdAMD64SigCacheAddDeferBase) (avoid% frees 216)
    (by decide) (fun q => (read_word _ _ q).trans (by decide)) fun _ h text => ?_
  have v288 : readLE _ (sp + 288) 8 = sc := h.holds (288, 8, sc) (.tail _ known)
  go_step text run [v288]
  refine ⟨h.get user 288 8 (by decide), ?_⟩
  refine Kept.put user h code 224 8 (x := sc) (avoid% frees 224) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run []
  refine Kept.put user h code 232 8 (x := sp + 216) (avoid% frees 232) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run []
  refine Kept.spill user h code 63 1 (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact flag) (by decide) fun _ h text => ?_
  replace h := h.forget (l' := armed sp sc ++ l) fun q mem => by
    simp only [armed, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
    tauto
  have most := cache.mostNow h.frame
  have map := cache.mapNow h.frame
  go_step text run [most, map]
  refine ⟨by simpa using user.read (cache.may 8 (by decide)), ?_⟩
  split_ifs
  · exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, .inl ⟨⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, by simp [put]⟩⟩⟩
  refine from_pc (a := here + 169) (by dsimp only; decide) ?_
  go_step text run [map]
  refine ⟨by simpa using user.read (cache.may 0 (by decide)), ?_⟩
  rw [ite_eq_right (by simpa using cache.made)]
  refine from_pc (a := here + 178) (by dsimp only; decide) ?_
  go_step text run []
  refine ⟨user.read cache.count, ?_⟩
  go_step text run []
  split_ifs
  · exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, .inr ⟨⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, by simp [put]⟩⟩⟩
  refine from_pc (a := here + 197) (by dsimp only; decide) ?_
  have clear : Segwit.Avoid (armed sp sc ++ l) [(112, 96)] layout.top := by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact frees.inner 112 96
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, run.low, run.high, BitVec.reduceAdd]
  refine Kept.wipe user h code 112 120 [] rfl (clear.inner 112 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 128 136 [] rfl (clear.inner 128 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 144 152 [] rfl (clear.inner 144 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 160 168 [] rfl (clear.inner 160 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 176 184 [] rfl (clear.inner 176 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, run.low, run.high, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine Kept.wipe user h code 192 200 [] rfl (clear.inner 192 16) (by decide) (by decide)
    fun _ h text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, .inr ⟨_, h,
    ⟨⟨by dsimp only; decide, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, rfl⟩, by simp [put]; decide, by simp [put], by simp [put]⟩⟩

end Add

end BtcLean.Impl.ISA.X86.SigCache
