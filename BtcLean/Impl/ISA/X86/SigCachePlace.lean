import BtcLean.Impl.ISA.X86.GoAsk
import BtcLean.Impl.ISA.X86.SigCacheAdd
import BtcLean.Impl.ISA.X86.SigCacheSlot

/-!
  # The new entry of Add of btcd's signature cache on x86-64

  Add builds the entry from its saved arguments in its frame and asks the map
  for a place. During a garbage collection it tells the collector about the
  move. Then it copies the entry to the place and calls the deferred release
  of the lock.

  Checked claims:
  * Each block from the new entry on reaches the next call or the return.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

/-- The new entry in the frame: the slices of the signature and the key. -/
abbrev entry (c cn cc k kn kc : Word) : Fields :=
  [(104, 8, kc), (96, 8, kn), (88, 8, k), (80, 8, cc), (72, 8, cn), (64, 8, c)]

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn cc k kn kc : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- The method builds the entry in its frame and asks the map for a place for
the hash in its argument slots. -/
theorem build (h : Kept p H layout sp g depth I start first (saved sc c cn cc k kn kc link ++ l)
      cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 316) sp g s) (r1 : s.regs 1 = sc)
    (avoid : Segwit.Avoid l [(64, 48)] layout.top) (cache : CacheObject p H I start sc M) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        (entry c cn cc k kn kc ++ saved sc c cn cc k kn kc link ++ l) cost m ∧
      Enters btcdAMD64MapAssignBase (here + 421) sp g m u ∧ u.regs 0 = mapType ∧
      u.regs 3 = M ∧ u.regs 1 = sp + 256 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have clear : Segwit.Avoid (saved sc c cn cc k kn kc link ++ l) [(64, 48)] layout.top := by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid
  refine from_pc run.pc ?_
  go_step text run [known% h 296 8 c]
  refine ⟨h.get user 296 8 (by decide), ?_⟩
  refine Kept.put user h code 64 8 (x := c) (clear.inner 64 8) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run [known% h 304 8 cn]
  refine ⟨h.get user 304 8 (by decide), ?_⟩
  refine Kept.put user h code 72 8 (x := cn) (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 72 8) (by decide) (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run [known% h 312 8 cc]
  refine ⟨h.get user 312 8 (by decide), ?_⟩
  refine Kept.put user h code 80 8 (x := cc) (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 80 8) (by decide) (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run [known% h 320 8 k]
  refine ⟨h.get user 320 8 (by decide), ?_⟩
  refine Kept.put user h code 88 8 (x := k) (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 88 8) (by decide) (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run [known% h 328 8 kn]
  refine ⟨h.get user 328 8 (by decide), ?_⟩
  refine Kept.put user h code 96 8 (x := kn) (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 96 8) (by decide) (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run [known% h 336 8 kc]
  refine ⟨h.get user 336 8 (by decide), ?_⟩
  refine Kept.put user h code 104 8 (x := kc) (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid.inner 104 8) (by decide) (fun q => read_word _ _ q) fun _ h text => ?_
  have map := cache.mapNow h.frame
  go_step text run [r1, map]
  replace h := h.forget (l' := entry c cn cc k kn kc ++ saved sc c cn cc k kn kc link ++ l)
    fun q mem => by
      simp only [entry, List.cons_append, List.nil_append, List.mem_cons]
        at mem ⊢
      tauto
  exact ⟨by simpa using user.read (cache.may 0 (by decide)), h.below user deep,
    by dsimp only; decide, _, .refl, _, h, ⟨⟨by dsimp only; decide, by simp [put],
      by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩,
    by simp [put]; decide, by simp [put], by simp [put]⟩

/-- The flag of the runtime that is set during a garbage collection. -/
abbrev collecting : Word := 0xfd5ef0

/-- During a garbage collection the method saves the place of the entry and
tells the collector about the move. -/
theorem marked (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 421) sp g s) (flag : Span p.readable collecting 4)
    (slot : Slot p H (s.regs 0)) (avoid : Segwit.Avoid l [(208, 8)] layout.top) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 468) sp g u ∧
        u.regs 0 = s.regs 0 ∨
      ∃ m, Kept p H layout sp g depth I start first ((208, 8, s.regs 0) :: l) cost m ∧
        Enters btcdAMD64BarrierMoveBase (here + 460) sp g m u ∧ u.regs 0 = entryType ∧
        u.regs 3 = s.regs 0 ∧ u.regs 1 = sp + 64 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨by rw [show here + 8641648#64 = collecting by decide]; exact user.read flag, ?_⟩
  split_ifs
  · exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide, run.stack,
      run.thread, run.low, run.high⟩, rfl⟩⟩
  refine from_pc (a := here + 430) (by dsimp only; decide) ?_
  go_step text run []
  refine Kept.put user h code 208 8 (x := s.regs 0) avoid (by decide) (fun q => read_word _ _ q)
    fun _ h text => ?_
  go_step text run []
  exact ⟨by simpa using user.read (slot.read.field 0 1 (by decide)), h.below user deep,
    by dsimp only; decide, _, .refl, .inr ⟨_, h, ⟨⟨by dsimp only; decide, by simp [put],
      by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩,
    by simp [put]; decide, by simp [put], by simp [put]⟩⟩

/-- After the barrier the method loads the place of the entry again. -/
theorem moved {a : Word} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs (here + 460) sp g s)
    (known : (208, 8, a) ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 468) sp g u ∧
        u.regs 0 = a := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have v208 : readLE _ (sp + 208) 8 = a := h.holds (208, 8, a) known
  go_step text 468 run [v208]
  exact ⟨h.get user 208 8 (by decide), by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩

end Add

end BtcLean.Impl.ISA.X86.SigCache
