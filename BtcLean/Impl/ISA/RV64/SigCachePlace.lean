import BtcLean.Impl.ISA.RV64.SigCacheAdd
import BtcLean.Impl.ISA.RV64.SigCacheValue
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The method Add of btcd's signature cache on RV64, after the assignment

  The assignment gives Add the place for the new entry. During a garbage
  collection Add first calls the write barrier. Then it copies the entry to
  its place and calls the deferred function, which releases the lock.

  Checked claims:
  * Each block of the method reaches the next call or the return.
  * When Add calls the deferred function, the place in the map has the six
    words of the entry.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages (btcdRV64Barrier)

set_option maxRecDepth 32768

namespace Add

variable {p : Permissions} {H : GoHeap} {sp g link sc M e : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}
  {x : Nat → Word}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- After the assignment the method goes to the copy, or it saves the address
of the place and calls the write barrier. -/
theorem placed (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 360) sp g s)
    (r10 : s.regs 10 = e) (slot : Slot p H e) (avoid : Segwit.Avoid l [(216, 8)] layout.top)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (jump : Linked p I start barrierJump) :
    CheckedArrives p s fun u =>
      (On l cost u.mem ∧ Runs (here + 396) sp g u ∧ u.regs 10 = e) ∨
        On ((216, 8, e) :: l) cost u.mem ∧
          Enters btcdRV64BarrierMoveBase (here + 394) sp g u.mem u ∧ u.regs 10 = entryType ∧
          u.regs 11 = e ∧ u.regs 12 = sp + 72 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  refine ⟨by convert flag using 1; decide, ?_⟩
  split_ifs
  · exact ⟨_, .refl, .inl ⟨b, ⟨rfl, run.stack, run.thread⟩, r10⟩⟩
  refine from_pc (a := here + 372#64) rfl ?_
  rv_step text run [r10]
  refine b.put code 216 8 (x := e) (avoid% avoid 216) (by decide)
    (fun q => Method.read_word _ _ q) fun _ b text => ?_
  rv_step text run [r10]
  refine ⟨⟨Nat.mod_one _, by simpa using slot.read.field 0 1 (by decide)⟩, ?_⟩
  refine from_pc (a := barrierJump.1) (by dsimp only; decide) ?_
  refine barrier_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, .inr ⟨b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩⟩

/-- After the write barrier the method loads the address of the place. -/
theorem noted (b : On ((216, 8, e) :: l) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 394) sp g s) :
    CheckedArrives p s fun u => On l cost u.mem ∧ Runs (here + 396) sp g u ∧ u.regs 10 = e := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have value : readLE s.mem (sp + 216) 8 = e := b.kept.holds (216, 8, e) (.head _)
  refine from_pc run.pc ?_
  rv_step text 396 run [value]
  exact ⟨b.kept.load 216 (by decide) rfl, _, .refl, b.forget fun _ => .tail _,
    ⟨rfl, run.stack, run.thread⟩, rfl⟩

/-- The method copies the entry to its place and calls the deferred
function. -/
theorem written (b : On (six 72 x ++ l) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 396) sp g s) (r10 : s.regs 10 = e) (slot : Slot p H e)
    (far : ∀ i, i < 48 → layout.top ≤ (e + word i - sp).toNat) (known : ∀ q ∈ armed sp sc, q ∈ l)
    (avoid : Segwit.Avoid l [(71, 1)] layout.top) :
    CheckedArrives p s fun u => On (six 72 x ++ l) cost u.mem ∧
      Enters btcdRV64SigCacheAddDeferBase (here + 462) sp g u.mem u ∧ u.regs 26 = sp + 224 ∧
        Segwit.Holds u.mem e (six 0 x) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10, slot% b 72 8 (x 0)]
  have read (off : Nat) (fits : off + 8 ≤ 344) (even : off % 8 = 0) :=
    b.kept.frame.load (off := off) fits even
  refine ⟨read 72 (by decide) rfl, ?_⟩
  refine slot.store b code ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩ 0
    (BitVec.add_zero e).symm (List.forall_mem_nil _) (by decide) fun q1 b f text => ?_
  have v1 : readLE q1 (sp + 80#64) 8 = x 1 := b.kept.holds (80, 8, x 1) (by simp)
  rv_step text run [r10, v1]
  refine ⟨read 80 (by decide) rfl, ?_⟩
  refine slot.store b code f 8 rfl (of_decide_eq_true rfl) (by decide) fun q2 b f text => ?_
  have v2 : readLE q2 (sp + 88#64) 8 = x 2 := b.kept.holds (88, 8, x 2) (by simp)
  rv_step text run [r10, v2]
  refine ⟨read 88 (by decide) rfl, ?_⟩
  refine slot.store b code f 16 rfl (of_decide_eq_true rfl) (by decide) fun q3 b f text => ?_
  have v3 : readLE q3 (sp + 96#64) 8 = x 3 := b.kept.holds (96, 8, x 3) (by simp)
  rv_step text run [r10, v3]
  refine ⟨read 96 (by decide) rfl, ?_⟩
  refine slot.store b code f 24 rfl (of_decide_eq_true rfl) (by decide) fun q4 b f text => ?_
  have v4 : readLE q4 (sp + 104#64) 8 = x 4 := b.kept.holds (104, 8, x 4) (by simp)
  rv_step text run [r10, v4]
  refine ⟨read 104 (by decide) rfl, ?_⟩
  refine slot.store b code f 32 rfl (of_decide_eq_true rfl) (by decide) fun q5 b f text => ?_
  have v5 : readLE q5 (sp + 112#64) 8 = x 5 := b.kept.holds (112, 8, x 5) (by simp)
  rv_step text run [r10, v5]
  refine ⟨read 112 (by decide) rfl, ?_⟩
  refine slot.store b code f 40 rfl (of_decide_eq_true rfl) (by decide) fun q6 b f text => ?_
  rv_step text run []
  have spare : Segwit.Avoid (six 72 x ++ l) [(71, 1)] layout.top := by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact avoid
  refine b.keep code 71 1 (m0 := q6) (x := 0) (P := Away layout.top sp e) spare (by decide)
    (fun q => by simp [readLE, storeLE]) (fun _ h => h.far) (fun _ _ => rfl) fun q b same text => ?_
  replace b := b.forget (l' := six 72 x ++ l) fun _ => .tail _
  have at_ {off : Nat} {v : Word} (fits : off + 8 ≤ 48) (one : readLE q6 (e + word off) 8 = v) :
      readLE q (e + word off) 8 = v := (Away.read same slot.read far off fits).trans one
  have holds : Segwit.Holds q e (six 0 x) := fun r one => by
    simp only [six, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact at_ (Nat.le_of_ble_eq_true rfl) (f.holds (_, 8, _) (by simp))
  have link : readLE q (sp + 240) 8 = sp + 224 :=
    b.kept.holds (240, 8, _) (List.mem_append_right _ (known _ (by simp)))
  have v : readLE q (sp + 224) 8 = btcdRV64SigCacheAddDeferBase :=
    b.kept.holds (224, 8, _) (List.mem_append_right _ (known _ (.head _)))
  rv_step text run [link, v]
  refine ⟨b.kept.load 240 (by decide) rfl, b.kept.load 224 (by decide) rfl, _, .refl, b,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, holds⟩

/-- An empty cache goes to the deferred function at once. -/
theorem skipped (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 472) sp g s)
    (known : ∀ q ∈ armed sp sc, q ∈ l) (r26 : s.regs 26 = sp + 224)
    (avoid : Segwit.Avoid l [(71, 1)] layout.top) :
    CheckedArrives p s fun u => On l cost u.mem ∧
      Enters btcdRV64SigCacheAddDeferBase (here + 482) sp g u.mem u ∧ u.regs 26 = sp + 224 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  refine b.lose code 71 1 avoid (by decide) fun q b text => ?_
  have v : readLE q (sp + 224) 8 = btcdRV64SigCacheAddDeferBase :=
    b.kept.holds (224, 8, _) (known _ (.head _))
  rv_step text run [v]
  exact ⟨b.kept.load 224 (by decide) rfl, _, .refl, b, ⟨⟨by dsimp only; decide, run.stack,
    run.thread⟩, rfl, rfl⟩, r26⟩

/-- The method returns after the deferred function. -/
theorem ends (b : On l cost s.mem) (code : Coded p I start) (known : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link)
    (run : Runs (here + 462) sp g s ∨ Runs (here + 482) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 248) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.kept.saved known
  rcases run with run | run <;>
  · refine from_pc run.pc ?_
    rv_step text run [saved, even]
    exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

end Add

end BtcLean.Impl.ISA.RV64.SigCache
