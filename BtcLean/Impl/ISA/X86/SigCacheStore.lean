import BtcLean.Impl.ISA.X86.SigCachePlace

/-!
  # The end of Add of btcd's signature cache on x86-64

  Add copies the entry to its place in the map and calls the deferred release
  of the lock through its closure. A cache for no entry calls it at once.
  Then the method returns.

  Checked claims:
  * The copy of the entry writes only its place, and the method then calls the
    deferred function with the address of its closure.
  * A cache for no entry calls the deferred function at once.
  * After the deferred function the method returns, on both paths.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The routine stores 16 bytes to a place that no routine relies on and
continues with its code in place. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.slotPair {p : Permissions} {H : GoHeap} {L : Layout}
    {sp g a b b' x y pc fs base : Word} {depth cost : Nat} {I : Word → Prop}
    {start first m : Memory} {l : Fields} {r : Nat → Word} {f : Flags}
    {code : Array (BitVec 8)} {post : State → Prop} (user : Canonical p)
    (h : Kept p H L sp g depth I start first l cost m) (text : Linked p I start (base, code))
    (slot : Slot p H a) (off : Nat) (fits : off + 16 ≤ 48) (at_ : b = a + word off)
    (at' : b' = a + word (off + 8))
    (run : ∀ q, Kept p H L sp g depth I start first l cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable b 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m b x) b' y, fs⟩ post := by
  have mem : (a, 48) ∈ [(a, 48)] := List.mem_singleton_self _
  have change : Changes [(a, 48)] m (storeLE 8 (storeLE 8 m b x) b' y) :=
    (Changes.store (off := off) mem (by omega) at_ _ _).trans
      (Changes.store (off := off + 8) mem (by omega) at' _ _)
  have k := h.share slot.shared change
  refine ⟨?_, run _ k (text.now k.frame)⟩
  rw [at_]
  exact user.write (slot.write.field off 16 fits)

namespace Add

variable {p : Permissions} {H : GoHeap} {sp g link sc a : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- The method copies the entry to its place and calls the deferred function
with the address of its closure. -/
theorem filled (h : Kept p H layout sp g depth I start first (armed sp sc ++ l) cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 468) sp g s) (r0 : s.regs 0 = a) (slot : Slot p H a)
    (flag : Segwit.Avoid l [(63, 1)] layout.top) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (armed sp sc ++ l) cost m ∧
      Enters btcdAMD64SigCacheAddDeferBase (here + 519) sp g m u ∧ u.regs 2 = sp + 216 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  refine ⟨h.get user 64 16 (by decide), Kept.slotPair user h code slot 0 (by decide)
    (BitVec.add_zero _).symm rfl fun _ h text => ?_⟩
  go_step text run [r0]
  refine ⟨h.get user 80 16 (by decide), Kept.slotPair user h code slot 16 (by decide) rfl rfl
    fun _ h text => ?_⟩
  go_step text run [r0]
  refine ⟨h.get user 96 16 (by decide), Kept.slotPair user h code slot 32 (by decide) rfl rfl
    fun _ h text => ?_⟩
  go_step text run []
  refine Kept.spill user h code 63 1 (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact flag) (by decide) fun _ h text => ?_
  have v232 : readLE _ (sp + 232) 8 = sp + 216 := h.holds (232, 8, sp + 216) (by simp)
  have v216 : readLE _ (sp + 216) 8 = btcdAMD64SigCacheAddDeferBase :=
    h.holds (216, 8, _) (List.mem_append_left _ (.head _))
  go_step text run [v232, v216]
  exact ⟨h.get user 232 8 (by decide), h.get user 216 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl, _, h, ⟨⟨rfl, by simp [put], by simp [put, run.thread],
      by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩, by simp [put]⟩

/-- A cache for no entry calls the deferred function at once. -/
theorem empty (h : Kept p H layout sp g depth I start first (armed sp sc ++ l) cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 528) sp g s) (r2 : s.regs 2 = sp + 216)
    (flag : Segwit.Avoid l [(63, 1)] layout.top) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (armed sp sc ++ l) cost m ∧
      Enters btcdAMD64SigCacheAddDeferBase (here + 543) sp g m u ∧ u.regs 2 = sp + 216 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine Kept.spill user h code 63 1 (by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact flag) (by decide) fun _ h text => ?_
  have v216 : readLE _ (sp + 216) 8 = btcdAMD64SigCacheAddDeferBase :=
    h.holds (216, 8, _) (List.mem_append_left _ (.head _))
  go_step text run [v216]
  exact ⟨h.get user 216 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl, _, h, ⟨⟨rfl, by simp [put], by simp [put, run.thread],
      by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩, by simp [put, r2]⟩

/-- After the deferred function the method returns. -/
theorem ended (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 519) sp g s) (known : (248, 8, link) ∈ l) :
    CheckedArrives p s fun u => Runs link (sp + word 256) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 248#64) 8 = link := h.holds (248, 8, link) known
  go_step text run [link']
  exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical,
    ⟨rfl, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩⟩

/-- In a cache for no entry the method returns after the deferred function as
well. -/
theorem cleared (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 543) sp g s) (known : (248, 8, link) ∈ l) :
    CheckedArrives p s fun u => Runs link (sp + word 256) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 248#64) 8 = link := h.holds (248, 8, link) known
  go_step text run [link']
  exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical,
    ⟨rfl, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩⟩

end Add

end BtcLean.Impl.ISA.X86.SigCache
