import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.BufferAsk
import BtcLean.Impl.ISA.RV64.SigCacheLinked
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # The deferred function of the method Add of btcd's signature cache on RV64

  Add defers the release of the lock. The compiler makes this function for it.
  Its closure holds the address of the cache.

  Checked claims:
  * Every run releases the lock, returns and changes nothing that its caller
    may rely on.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Release

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64SigCacheAddDeferBase

/-- The code of the function. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdRV64SigCacheAddDefer)

/-- The frame of the function. It has no argument. -/
abbrev layout : Layout := ⟨16, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link sc M ptr : Word}
  {depth d fee : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The function loads the address of the cache from its closure and calls the
release of the lock. -/
theorem asks (b : Stage p H layout [] sp g depth I start first [] 0 s.mem)
    (code : Coded p I start) (run : Runs here (sp + word 16) g s) (back : s.regs 1 = link)
    (r26 : s.regs 26 = ptr) (even : ptr.toNat % 8 = 0)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 16)
    (closed : readLE first (ptr + 8) 8 = sc) (jump : Linked p I start unlockJump) :
    CheckedArrives p s fun u =>
      Stage p H layout [] sp g depth I start first [(0, 8, link)] 0 u.mem ∧
      Enters btcdRV64RWMutexUnlockBase (here + 32) sp g u.mem u ∧ u.regs 10 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 16 16 back
  have value : readLE _ (ptr + 8) 8 = sc :=
    (b.effect.read (source.2.1.field 8 8 (by decide))
      (b.kept.clear (Source.part source 8 8 (by decide)))).trans closed
  rv_step text run [r26, value]
  refine ⟨Spend.rvSlot source.1 even (size := 16) (n := 8) (off := 8) (by decide)
    (.inr (.inr rfl)) (by decide), ?_⟩
  refine from_pc (a := unlockJump.1) (by dsimp only; decide) ?_
  refine unlock_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- After the release the function returns. -/
theorem leaves {cost : Nat}
    (b : Stage p H layout [] sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Coded p I start) (even : link &&& ~~~1 = link) (run : Runs (here + 32) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 16) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have ⟨saved, access⟩ := b.kept.saved (link := link) (.head _)
  rv_step text run [saved, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- Every run releases the lock and changes nothing that its caller may rely
on. -/
theorem release_run (enter : GoEnter p H depth 8 here btcdRV64SigCacheAddDefer I start s)
    (tools : CacheTools p lib H d fee sc M) (codes : ∀ t ∈ addCodes, Linked p I start t)
    (even : (s.regs 26).toNat % 8 = 0)
    (source : Source p H ⟨s.regs 2, depth, 8⟩ s.mem (s.regs 26) 16)
    (closed : readLE s.mem (s.regs 26 + 8) 8 = sc) (deep : 16 + d ≤ depth)
    (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Spares p H fee (fun _ => []) s t) s := by
  have lower : Source p H ⟨s.regs 2 - word layout.frame, d, layout.top⟩ s.mem (s.regs 26) 16 :=
    source.callee enter.frame.held (k := 16) (d := d) deep (show 24 ≤ 16 + 8 by decide)
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := d) (rs := []) enter deep
    (by decide)
  have code := codes _ (.tail _ (.head _))
  refine Served.block (asks b code run rfl rfl even lower closed
    (codes _ (by simp [addCodes]))) fun u ⟨b, at_, r10⟩ => ?_
  have left := b.effect.grown.room
  refine b.ask at_ tools.unlock (codes _ (by simp [addCodes])) le_rfl (by decide) (by decide)
    r10 (by omega) fun v run gone => ?_
  have b := b.left at_ gone (of_decide_eq_true rfl) (by decide)
  refine Served.block (leaves b code enter.even run) fun w ⟨run, same⟩ => .done ?_
  rw [← same] at b
  have ⟨back, effect⟩ := close b run
  refine ⟨back, (effect.wider le_rfl fun x _ _ r mem => ?_).weaken (by omega)⟩
  obtain rfl : r = (s.regs 2 + 8, 0) := by simpa using mem
  exact Nat.zero_le _

end Release

end BtcLean.Impl.ISA.RV64.SigCache
