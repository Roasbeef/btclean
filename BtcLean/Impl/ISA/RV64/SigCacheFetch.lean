import BtcLean.Impl.ISA.RV64.SigCacheExists
import BtcLean.Impl.ISA.RV64.SigCacheValue

/-!
  # The entry that Exists reads from btcd's signature cache on RV64

  The lookup returns the address of a value in the map. Exists copies the value
  to a local entry and then copies that entry once more, because the compiler
  keeps the result of the lookup apart from the variable.

  Checked claims:
  * If the value lies outside the frame, the copy has its six words.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Exists

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn k kn e : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- After the lookup the method copies the value at `e` to a local entry. If
the value lies outside the frame, the copy has its six words. -/
theorem fetch (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 150) sp g s)
    (r10 : s.regs 10 = e) (even : e.toNat % 8 = 0) (read : Span p.readable e 48)
    (avoid : Segwit.Avoid l [(96, 48)] layout.top) :
    CheckedArrives p s fun u => Runs (here + 202) sp g u ∧ u.regs 11 = s.regs 11 ∧
      u.regs 6 = sp + 96 ∧ ∃ x : Nat → Word, On (six 96 x ++ l) cost u.mem ∧
        ((∀ i, i < 48 → seen ≤ (e + word i - sp).toNat) →
          ∀ j, j < 6 → x j = readLE s.mem (e + word (8 * j)) 8) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  have may (off : Nat) (fits : off + 8 ≤ 48) (lined : off % 8 = 0) :
      DataAccess p.readable (e + word off) 8 := by
    have low := read.1
    refine ⟨?_, read.field off 8 fits⟩
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have first : DataAccess p.readable e 8 := by
    simpa [word] using may 0 (by decide) rfl
  have far : ∀ a, Away layout.top sp e a → layout.top ≤ (a - sp).toNat := fun _ h => h.far
  refine ⟨first, ?_⟩
  refine b.keep code 96 8 (m0 := s.mem) (avoid% avoid 96) (by decide)
    (fun q => Method.read_word _ _ q) far (fun _ _ => rfl) fun q1 b s1 text => ?_
  rv_step text run [r10]
  refine ⟨may 8 (by decide) rfl, ?_⟩
  refine b.keep code 104 8 (avoid% avoid 104) (by decide)
    (fun q => Method.read_word _ _ q) far s1 fun q2 b s2 text => ?_
  rv_step text run [r10]
  refine ⟨may 16 (by decide) rfl, ?_⟩
  refine b.keep code 112 8 (avoid% avoid 112) (by decide)
    (fun q => Method.read_word _ _ q) far s2 fun q3 b s3 text => ?_
  rv_step text run [r10]
  refine ⟨may 24 (by decide) rfl, ?_⟩
  refine b.keep code 120 8 (avoid% avoid 120) (by decide)
    (fun q => Method.read_word _ _ q) far s3 fun q4 b s4 text => ?_
  rv_step text run [r10]
  refine ⟨may 32 (by decide) rfl, ?_⟩
  refine b.keep code 128 8 (avoid% avoid 128) (by decide)
    (fun q => Method.read_word _ _ q) far s4 fun q5 b s5 text => ?_
  rv_step text run [r10]
  refine ⟨may 40 (by decide) rfl, ?_⟩
  refine b.keep code 136 8 (avoid% avoid 136) (by decide)
    (fun q => Method.read_word _ _ q) far s5 fun q6 b s6 text => ?_
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, fun j => match j with
    | 0 => readLE s.mem e 8
    | 1 => readLE q1 (e + 8) 8
    | 2 => readLE q2 (e + 16) 8
    | 3 => readLE q3 (e + 24) 8
    | 4 => readLE q4 (e + 32) 8
    | _ => readLE q5 (e + 40) 8, b.forget fun q mem => ?_, fun out j lt => ?_⟩
  · simp only [six, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
    tauto
  interval_cases j
  · exact congrArg (readLE s.mem · 8) (BitVec.add_zero e).symm
  · exact Away.read s1 read out 8 (by decide)
  · exact Away.read s2 read out 16 (by decide)
  · exact Away.read s3 read out 24 (by decide)
  · exact Away.read s4 read out 32 (by decide)
  exact Away.read s5 read out 40 (by decide)

variable {x : Nat → Word}

/-- The method copies the local entry once more and comes to the addition that
ends its reading. -/
theorem copy (b : On (six 96 x ++ l) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 202) sp g s) (r6 : s.regs 6 = sp + 96) (known : (88, 8, sc + 16) ∈ l)
    (avoid : Segwit.Avoid l [(40, 48)] layout.top) :
    CheckedArrives p s fun u => On (six 40 x ++ l) cost u.mem ∧ Runs (here + 260) sp g u ∧
      u.regs 5 = -1 ∧ u.regs 6 = sc + 16 ∧ u.regs 11 = s.regs 11 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have v0 : readLE s.mem (sp + 96) 8 = x 0 := b.kept.holds (96, 8, x 0) (by simp)
  refine from_pc run.pc ?_
  rv_step text run [r6, v0]
  refine ⟨b.kept.load 96 (by decide) rfl, ?_⟩
  refine b.put code 40 8 (avoid% avoid 40) (by decide) (fun q => Method.read_word _ _ q)
    fun q1 b text => ?_
  have v1 : readLE q1 (sp + 104#64) 8 = x 1 := b.kept.holds (104, 8, x 1) (by simp)
  rv_step text run [r6, v1]
  refine ⟨b.kept.load 104 (by decide) rfl, ?_⟩
  refine b.put code 48 8 (avoid% avoid 48) (by decide) (fun q => Method.read_word _ _ q)
    fun q2 b text => ?_
  have v2 : readLE q2 (sp + 112#64) 8 = x 2 := b.kept.holds (112, 8, x 2) (by simp)
  rv_step text run [r6, v2]
  refine ⟨b.kept.load 112 (by decide) rfl, ?_⟩
  refine b.put code 56 8 (avoid% avoid 56) (by decide) (fun q => Method.read_word _ _ q)
    fun q3 b text => ?_
  have v3 : readLE q3 (sp + 120#64) 8 = x 3 := b.kept.holds (120, 8, x 3) (by simp)
  rv_step text run [r6, v3]
  refine ⟨b.kept.load 120 (by decide) rfl, ?_⟩
  refine b.put code 64 8 (avoid% avoid 64) (by decide) (fun q => Method.read_word _ _ q)
    fun q4 b text => ?_
  have v4 : readLE q4 (sp + 128#64) 8 = x 4 := b.kept.holds (128, 8, x 4) (by simp)
  rv_step text run [r6, v4]
  refine ⟨b.kept.load 128 (by decide) rfl, ?_⟩
  refine b.put code 72 8 (avoid% avoid 72) (by decide) (fun q => Method.read_word _ _ q)
    fun q5 b text => ?_
  have v5 : readLE q5 (sp + 136#64) 8 = x 5 := b.kept.holds (136, 8, x 5) (by simp)
  rv_step text run [r6, v5]
  refine ⟨b.kept.load 136 (by decide) rfl, ?_⟩
  refine b.put code 80 8 (avoid% avoid 80) (by decide) (fun q => Method.read_word _ _ q)
    fun q6 b text => ?_
  have v6 : readLE q6 (sp + 88) 8 = sc + 16 :=
    b.kept.holds (88, 8, sc + 16) (by simp only [six, List.mem_append, List.mem_cons]; tauto)
  rv_step text 260 run [v6]
  refine ⟨b.kept.load 88 (by decide) rfl, _, .refl, b.forget fun q mem => ?_,
    ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩
  simp only [six, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
  tauto

end Exists

end BtcLean.Impl.ISA.RV64.SigCache
