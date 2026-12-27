import BtcLean.Impl.ISA.X86.SigCacheAdd

/-!
  # The eviction of an old entry by Add of btcd's signature cache on x86-64

  If the map is full, Add takes the first key of an iteration over it, copies
  the key to its frame and deletes it from the map.

  Checked claims:
  * After the start of the iteration the method deletes the key that it found,
    or goes on if there was none.
  * After the deletion the method loads the address of the cache again.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

variable {p : Permissions} {H : GoHeap} {sp g sc M : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- After the start of the iteration the method copies the key that it found to
its frame and deletes it. Without a key it goes on. -/
theorem iterated (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 246) sp g s) (known : (288, 8, sc) ∈ l)
    (avoid : Segwit.Avoid l [(31, 32)] layout.top) (cache : CacheObject p H I start sc M)
    (key : readLE s.mem (sp + 112) 8 ≠ 0 → Span p.readable (readLE s.mem (sp + 112) 8) 32) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 308) sp g u ∨
      ∃ m, Kept p H layout sp g depth I start first l cost m ∧
        Enters btcdAMD64MapDeleteBase (here + 308) sp g m u ∧ u.regs 0 = mapType ∧
        u.regs 3 = M ∧ u.regs 1 = sp + 31 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  split_ifs with none
  · exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩⟩⟩
  have span := key (by simpa using none)
  refine from_pc (a := here + 261) (by dsimp only; decide) ?_
  go_step text run []
  refine ⟨by simpa using user.read (span.field 0 16 (by decide)), Kept.blank user h code 31 39 rfl
    (avoid.inner 31 16) (by decide) fun _ h text => ?_⟩
  go_step text run []
  refine ⟨by simpa using user.read (span.field 16 16 (by decide)), Kept.blank user h code 47 55
    rfl (avoid.inner 47 16) (by decide) fun _ h text => ?_⟩
  have v288 : readLE _ (sp + 288) 8 = sc := h.holds (288, 8, sc) known
  have map := cache.mapNow h.frame
  go_step text run [v288, map]
  refine ⟨h.get user 288 8 (by decide), ?_⟩
  exact ⟨by simpa using user.read (cache.may 0 (by decide)), h.below user deep,
    by dsimp only; decide, _, .refl, .inr ⟨_, h, ⟨⟨by dsimp only; decide, by simp [put],
      by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩,
    by simp [put]; decide, by simp [put], by simp [put]⟩⟩

/-- After the deletion the method loads the address of the cache again. -/
theorem reloaded (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs (here + 308) sp g s)
    (known : (288, 8, sc) ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 316) sp g u ∧
        u.regs 1 = sc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have v288 : readLE _ (sp + 288) 8 = sc := h.holds (288, 8, sc) known
  go_step text 316 run [v288]
  exact ⟨h.get user 288 8 (by decide), by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩

end Add

end BtcLean.Impl.ISA.X86.SigCache
