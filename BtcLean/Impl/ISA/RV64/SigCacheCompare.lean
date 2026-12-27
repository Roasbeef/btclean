import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.RV64.MethodCompares
import BtcLean.Impl.ISA.RV64.SigCacheExists

/-!
  # The comparison at the end of Exists on RV64

  Exists releases the lock and then compares the key and the signature of the
  entry with its arguments. It calls the comparison of the runtime only if the
  lengths agree.

  Checked claims:
  * Each block reaches the next call or the return.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (read_low)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Exists

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn k kn e : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- After the second addition a negative count means that a writer waits. The
method then saves the result of the lookup and calls the slow path. -/
theorem released (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 264) sp g s)
    (known : (184, 8, sc) ∈ l) (avoid : Segwit.Avoid l [(39, 1)] layout.top)
    (jump : Linked p I start wakeJump) :
    CheckedArrives p s fun u =>
      On l cost u.mem ∧ Runs (here + 292) sp g u ∧ u.regs 11 = s.regs 11 ∨
      On ((39, 1, s.regs 11 &&& 0xff) :: l) cost u.mem ∧
        Enters btcdRV64ReadUnlockSlowBase (here + 288) sp g u.mem u ∧ u.regs 10 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  split_ifs
  · exact ⟨_, .refl, .inl ⟨b, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩
  refine from_pc (a := here + 276#64) rfl ?_
  rv_step text run []
  refine b.put code 39 1 (x := s.regs 11 &&& 0xff) avoid (by decide)
    (fun q => read_low q _ _) fun q b text => ?_
  have cell : readLE q (sp + 184) 8 = sc := b.kept.holds (184, 8, sc) (.tail _ known)
  rv_step text run [cell]
  refine ⟨b.kept.load 184 (by decide) rfl, ?_⟩
  refine from_pc (a := wakeJump.1) (by dsimp only; decide) ?_
  refine wake_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, .inr ⟨b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩⟩

/-- After the slow path the method loads the result of the lookup again. -/
theorem woken (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 288) sp g s)
    {v : Word} (known : (39, 1, v) ∈ l) :
    CheckedArrives p s fun u => On l cost u.mem ∧ Runs (here + 292) sp g u ∧ u.regs 11 = v := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have value : readLE s.mem (sp + 39) 1 = v := b.kept.holds (39, 1, v) known
  refine from_pc run.pc ?_
  rv_step text 292 run [value]
  exact ⟨b.kept.get 39 1 (by decide) rfl (by decide) (by decide), _, .refl, b,
    ⟨rfl, run.stack, run.thread⟩, rfl⟩

/-- The return of the method with the value of register 10. -/
theorem leave (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 364) sp g s)
    (known : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.regs 10 = s.regs 10 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨home, access⟩ := b.kept.saved (link := link) known
  refine from_pc run.pc ?_
  rv_step text run [home, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

variable {x : Nat → Word}

/-- The words of the entry and of the arguments that the method compares. -/
abbrev compared (x : Nat → Word) (c cn k kn link : Word) : Fields :=
  [(40, 8, x 0), (48, 8, x 1), (64, 8, x 3), (72, 8, x 4), (192, 8, c), (200, 8, cn), (216, 8, k),
    (224, 8, kn), (0, 8, link)]

/-- Without an entry the method returns zero. With one it compares the lengths
of the keys, and if they agree it compares the bytes. -/
theorem keys (b : On (compared x c cn k kn link) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 292) sp g s) :
    CheckedArrives p s fun u => On (compared x c cn k kn link) cost u.mem ∧
      (s.regs 11 &&& 0xff = 0 ∧ Runs (here + 364) sp g u ∧ u.regs 10 = 0 ∨
        s.regs 11 &&& 0xff ≠ 0 ∧ (kn ≠ x 4 ∧ Runs (here + 322) sp g u ∧ u.regs 10 = 0 ∨
          kn = x 4 ∧ Enters btcdRV64MemEqualTrampolineBase (here + 322) sp g u.mem u ∧
            u.regs 10 = x 3 ∧ u.regs 11 = k ∧ u.regs 12 = x 4)) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  by_cases miss : s.regs 11 &&& 0xff = 0
  · rw [ite_eq_left (by simpa using miss)]
    refine from_pc (a := here + 362#64) rfl ?_
    rv_step text 364 run []
    exact ⟨_, .refl, b, .inl ⟨miss, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩
  rw [ite_eq_right (by simpa using miss)]
  refine from_pc (a := here + 300#64) rfl ?_
  rv_step text run [slot% b 72 8 (x 4), slot% b 224 8 kn]
  refine ⟨b.kept.load 72 (by decide) rfl, b.kept.load 224 (by decide) rfl, ?_⟩
  by_cases same : kn = x 4
  · rw [ite_eq_left (by simpa using same)]
    refine from_pc (a := here + 314#64) rfl ?_
    rv_step text run [slot% b 64 8 (x 3), slot% b 216 8 k]
    refine ⟨b.kept.load 64 (by decide) rfl, b.kept.load 216 (by decide) rfl, ?_⟩
    exact ⟨_, .refl, b, .inr ⟨miss, .inr ⟨same, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩,
      rfl, rfl⟩, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right (by simpa using same)]
  refine from_pc (a := here + 308#64) rfl ?_
  rv_step text 322 run []
  exact ⟨_, .refl, b, .inr ⟨miss, .inl ⟨same, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩⟩

/-- If the keys differ, the method returns zero. Otherwise it compares the
signatures in the same way. -/
theorem signatures (b : On (compared x c cn k kn link) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 322) sp g s) :
    CheckedArrives p s fun u => On (compared x c cn k kn link) cost u.mem ∧
      ((s.regs 10 &&& 0xff = 0 ∨ cn ≠ x 1) ∧ Runs (here + 364) sp g u ∧ u.regs 10 = 0 ∨
        s.regs 10 &&& 0xff ≠ 0 ∧ cn = x 1 ∧
          Enters btcdRV64MemEqualTrampolineBase (here + 352) sp g u.mem u ∧
            u.regs 10 = x 0 ∧ u.regs 11 = c ∧ u.regs 12 = x 1) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  by_cases miss : s.regs 10 &&& 0xff = 0
  · rw [ite_eq_left (by simpa using miss)]
    refine from_pc (a := here + 356#64) rfl ?_
    rv_step text 364 run []
    exact ⟨_, .refl, b, .inl ⟨.inl miss, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩
  rw [ite_eq_right (by simpa using miss)]
  refine from_pc (a := here + 330#64) rfl ?_
  rv_step text run [slot% b 48 8 (x 1), slot% b 200 8 cn]
  refine ⟨b.kept.load 48 (by decide) rfl, b.kept.load 200 (by decide) rfl, ?_⟩
  by_cases same : cn = x 1
  · rw [ite_eq_left (by simpa using same)]
    refine from_pc (a := here + 344#64) rfl ?_
    rv_step text run [slot% b 40 8 (x 0), slot% b 192 8 c]
    refine ⟨b.kept.load 40 (by decide) rfl, b.kept.load 192 (by decide) rfl, ?_⟩
    exact ⟨_, .refl, b, .inr ⟨miss, same, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩,
      rfl, rfl⟩, rfl, rfl, rfl⟩⟩
  rw [ite_eq_right (by simpa using same)]
  refine from_pc (a := here + 338#64) rfl ?_
  rv_step text 364 run []
  exact ⟨_, .refl, b, .inl ⟨.inr same, ⟨rfl, run.stack, run.thread⟩, rfl⟩⟩

/-- After the comparison of the signatures the method goes to its return. -/
theorem last (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 352) sp g s) :
    CheckedArrives p s fun u => On l cost u.mem ∧ Runs (here + 364) sp g u ∧
      u.regs 10 = s.regs 10 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 364 run []
  exact ⟨_, .refl, b, ⟨rfl, run.stack, run.thread⟩, rfl⟩

end Exists

end BtcLean.Impl.ISA.RV64.SigCache
