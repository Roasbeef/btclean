import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.BufferKeep
import BtcLean.Impl.ISA.RV64.SigCacheLinked
import BtcLean.Impl.ISA.RV64.SigCacheObject
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # The method Add of btcd's signature cache on RV64, up to the full map

  Add takes the lock of the cache for writing and defers its release. A cache
  for no entry stays empty. If the map is full, Add starts an iteration over
  it to find an old key.

  Checked claims:
  * Each block of the method reaches the next call, the copy of the entry or
    the end of the method.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64SigCacheAddBase

/-- The code of the method. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdRV64SigCacheAdd)

/-- The frame of the method and its argument slots. -/
abbrev layout : Layout := ⟨248, 88⟩

/-- The saved arguments: the cache, the slices of the signature and the key,
and the return address. -/
abbrev saved (sc c cn cc k kn kc link : Word) : Fields :=
  [(288, 8, sc), (296, 8, c), (304, 8, cn), (312, 8, cc), (320, 8, k), (328, 8, kn), (336, 8, kc),
    (0, 8, link)]

/-- The closure of the deferred function with the address of the closure. -/
abbrev armed (sp sc : Word) : Fields :=
  [(224, 8, btcdRV64SigCacheAddDeferBase), (232, 8, sc), (240, 8, sp + 224)]

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn cc k kn kc : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {w : Nat → Word}
  {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- From its entry the method saves its arguments and calls the lock. -/
theorem invoke (b : On (quad 256 w) cost s.mem) (code : Coded p I start)
    (run : Runs here (sp + word 248) g s) (back : s.regs 1 = link) (r10 : s.regs 10 = sc)
    (r11 : s.regs 11 = c) (r12 : s.regs 12 = cn) (r13 : s.regs 13 = cc) (r14 : s.regs 14 = k)
    (r15 : s.regs 15 = kn) (r16 : s.regs 16 = kc) (cache : CacheObject p H I start sc M)
    (jump : Linked p I start lockJump) :
    CheckedArrives p s fun u => On (quad 256 w ++ saved sc c cn cc k kn kc link) cost u.mem ∧
      Enters btcdRV64RWMutexLockBase (here + 86) sp g u.mem u ∧ u.regs 10 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_enter code b text run 248 128 back (quad 256 w)
  rv_step text run [r10]
  desk_put code b text 240 0 rfl
  rv_step text run [r10]
  desk_put code b text 288 sc rfl
  rv_step text run [r16]
  desk_put code b text 336 kc rfl
  rv_step text run [r15]
  desk_put code b text 328 kn rfl
  rv_step text run [r14]
  desk_put code b text 320 k rfl
  rv_step text run [r13]
  desk_put code b text 312 cc rfl
  rv_step text run [r12]
  desk_put code b text 304 cn rfl
  rv_step text run [r11]
  desk_put code b text 296 c rfl
  rv_step text run [r10]
  desk_lose code b text 71 1
  rv_step text run [r10]
  refine ⟨⟨Nat.mod_one _, by simpa using cache.lock.field 0 1 (by decide)⟩, ?_⟩
  desk_forget b (quad 256 w ++ saved sc c cn cc k kn kc link)
  refine from_pc (a := lockJump.1) (by dsimp only; decide) ?_
  refine lock_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩, r10⟩

/-- Under the lock the method stores the closure of the deferred function. It
goes to its end if the cache holds no entry, to the assignment if the map has
room, and otherwise starts an iteration. -/
theorem locked (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 86) sp g s)
    (known : (288, 8, sc) ∈ l) (avoid : Segwit.Avoid l [(71, 1)] layout.top)
    (frees : Segwit.Avoid l [(120, 128)] layout.top)
    (cache : CacheObject p H I start sc M) (jump : Linked p I start nextJump) :
    CheckedArrives p s fun u => On (armed sp sc ++ l) cost u.mem ∧
      (Runs (here + 472) sp g u ∧ u.regs 26 = sp + 224 ∨ Runs (here + 318) sp g u ∧ u.regs 5 = sc ∨
        Enters btcdRV64MapIterStartBase (here + 206) sp g u.mem u ∧ u.regs 10 = mapType ∧
          u.regs 11 = M ∧ u.regs 12 = sp + 120) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  refine b.put code 224 8 (x := btcdRV64SigCacheAddDeferBase) (avoid% frees 224) (by decide)
    (fun q => (Method.read_word _ _ q).trans (by decide)) fun q1 b text => ?_
  have v0 : readLE q1 (sp + 288) 8 = sc := b.kept.holds (288, 8, sc) (.tail _ known)
  rv_step text run [v0]
  refine ⟨b.kept.load 288 (by decide) rfl, ?_⟩
  refine b.put code 232 8 (x := sc) (avoid% frees 232) (by decide)
    (fun q => Method.read_word _ _ q) fun q2 b text => ?_
  rv_step text run [v0]
  refine b.put code 240 8 (x := sp + 224) (avoid% frees 240) (by decide)
    (fun q => Method.read_word _ _ q) fun q3 b text => ?_
  rv_step text run [v0]
  refine b.lose code 71 1 ?_ (by decide) fun q4 b text => ?_
  · repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid
  replace b := b.forget (l' := armed sp sc ++ l) fun q mem => by
    simp only [armed, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
    tauto
  have most := cache.mostNow b.kept.frame
  have map := cache.mapNow b.kept.frame
  rv_step text run [most, map]
  refine ⟨cache.may 8 (by decide) rfl, ?_⟩
  split_ifs
  · exact ⟨_, .refl, b, .inl ⟨⟨rfl, run.stack, run.thread⟩, rfl⟩⟩
  refine from_pc (a := here + 120#64) rfl ?_
  rv_step text run [map]
  refine ⟨cache.may 0 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simpa using cache.made)]
  refine from_pc (a := here + 128#64) rfl ?_
  rv_step text run [map]
  refine ⟨cache.count, ?_⟩
  refine from_pc (a := here + 138#64) rfl ?_
  rv_step text run []
  split_ifs
  · exact ⟨_, .refl, b, .inr (.inl ⟨⟨rfl, run.stack, run.thread⟩, rfl⟩)⟩
  refine from_pc (a := here + 144#64) rfl ?_
  rv_step text run []
  have clear : Segwit.Avoid (armed sp sc ++ l) [(120, 96)] layout.top := by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact frees.inner 120 96
  iterate 11
    refine b.lose code _ 8 (clear.inner _ 8) (by decide) fun _ b text => ?_
    rv_step text run []
  refine b.lose code 208 8 (clear.inner 208 8) (by decide) fun _ b text => ?_
  rv_step text run []
  refine from_pc (a := nextJump.1) (by dsimp only; decide) ?_
  refine next_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, .inr (.inr ⟨⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩,
    rfl, rfl, rfl⟩)⟩

end Add

end BtcLean.Impl.ISA.RV64.SigCache
