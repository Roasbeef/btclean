import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.ScriptProgramVerify

/-!
  # verifyWitnessProgram enters the Taproot case on RV64

  For version one and a program of 32 bytes the function first computes the
  serialized size of the witness. A spend by the output key does not use this
  size. A tapscript gets its signature budget from it.

  Checked claims:
  * With the Taproot rule on and a witness that is not empty, every run
    reaches the loop over the items.
  * The loop ends after the last item. X6 then has the size of the count, of all
    items and of their lengths.
  * The function then asks for a new object for the Taproot data of the engine.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn linkPut put)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessScriptHash (entered)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S sp g link vm wit cap prog : Word}
  {D depth n : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}
  {r : Nat → Word} {x : Word}

/-- The number of bytes of the CompactSize encoding of a number. -/
def prefixWord (x : Word) : Word :=
  if x.toNat < 253 then 1 else if x.toNat < 2 ^ 16 then 3 else if x.toNat < 2 ^ 32 then 5 else 9

private theorem limits : (253 : Word).toNat = 253 ∧
    (BitVec.signExtend 64 (BitVec.truncate 32 (65536 + -1 : Word))).toNat = 65535 ∧
    ((-1 : Word) >>> 32).toNat = 4294967295 := by decide

private theorem prefix_one {x : Word} (one : ¬decide ((253 : Word).toNat ≤ x.toNat) = true) :
    1 = prefixWord x := by
  rw [decide_eq_true_iff, limits.1] at one
  rw [prefixWord, ite_eq_left (by omega)]

private theorem prefix_three {x : Word} (one : decide ((253 : Word).toNat ≤ x.toNat) = true)
    (two : ¬decide ((BitVec.signExtend 64 (BitVec.truncate 32 (65536 + -1 : Word))).toNat <
      x.toNat) = true) : 3 = prefixWord x := by
  rw [decide_eq_true_iff, limits.1] at one
  rw [decide_eq_true_iff, limits.2.1] at two
  rw [prefixWord, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem prefix_five {x : Word} (one : decide ((253 : Word).toNat ≤ x.toNat) = true)
    (two : decide ((BitVec.signExtend 64 (BitVec.truncate 32 (65536 + -1 : Word))).toNat <
      x.toNat) = true) (three : ¬decide (((-1 : Word) >>> 32).toNat < x.toNat) = true) :
    5 = prefixWord x := by
  rw [decide_eq_true_iff, limits.1] at one
  rw [decide_eq_true_iff, limits.2.1] at two
  rw [decide_eq_true_iff, limits.2.2] at three
  rw [prefixWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem prefix_nine {x : Word} (one : decide ((253 : Word).toNat ≤ x.toNat) = true)
    (two : decide ((BitVec.signExtend 64 (BitVec.truncate 32 (65536 + -1 : Word))).toNat <
      x.toNat) = true) (three : decide (((-1 : Word) >>> 32).toNat < x.toNat) = true) :
    9 = prefixWord x := by
  rw [decide_eq_true_iff, limits.1] at one
  rw [decide_eq_true_iff, limits.2.1] at two
  rw [decide_eq_true_iff, limits.2.2] at three
  rw [prefixWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The size of the first `n` items with their lengths. -/
def rowsWeight (m : Memory) (wit : Word) : Nat → Word
  | 0 => 0
  | j + 1 => rowsWeight m wit j + (prefixWord (readLE m (wit + word (24 * j) + 8) 8) +
      readLE m (wit + word (24 * j) + 8) 8)

/-- The function enters its frame and reaches the loop over the witness. -/
theorem keyEnter (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(8, 32)] [] 0 s.mem)
    (deep : 384 ≤ D) (pc : s.pc = verify) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = word n) (few : 0 < n ∧ n < 2 ^ 60) (more : s.regs 13 = cap)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (program : readLE start (vm + 392) 8 = prog ∧ readLE start (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE start (vm + 384) 8 = 1)
    (plain : readLE start (vm + 82) 1 = 0) (active : readLE start vm 4 &&& 65536 ≠ 0) :
    CheckedArrives p s fun u =>
      InVerify p H (S - word 384) g (D - 384) I start start (verify + 1852)
        (entered link vm wit (word n) cap) 0 u ∧
        u.regs 5 = 253 ∧ u.regs 8 = 0 ∧ u.regs 11 = wit ∧ u.regs 12 = word n ∧
        u.regs 6 = prefixWord (word n) := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 384, D - 384, 424⟩ g I start start verifyArea [] 0
      s.mem := h.deeper (k := 384) deep rfl
  have base : S + -384 = S - word 384 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -256).toNat = S.toNat - 256 := by
    rw [show S + -256 = S - word 256 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [engine]
  refine put seat code 392 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [more]
  refine put seat code 416 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [count]
  refine put seat code 408 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [list]
  refine put seat code 400 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have get (off n : Nat) (fits : off + n ≤ 440) := seat.frame.read (input.field off n fits)
  have e0 := (get 392 8 (by decide)).trans program.1
  have e1 := (get 400 8 (by decide)).trans program.2
  have e3 := (get 384 8 (by decide)).trans version
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 := Spend.rvSlot read align fits (by decide) even
  have e4 := (get 82 1 (by decide)).trans plain
  have e5 := get 0 4 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e0 e1 e3 e4 e5
  have b82 : DataAccess p.readable (vm + 82) 1 :=
    Spend.rvSlot read align (by decide) (by decide) (by decide)
  have b0 : DataAccess p.readable vm 4 := by
    have h := Spend.rvSlot (off := 0) (n := 4) read align (by decide) (by decide) (by decide)
    rwa [show vm + 0 = vm from BitVec.add_zero _] at h
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e0, e1]
  refine ⟨acc 400 (by decide) (by decide), acc 392 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e3]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  rw [ite_eq_right (by simpa using some_)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e3]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e4]
  refine ⟨b82, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e5]
  refine ⟨b0, ?_⟩
  rw [ite_eq_right (by simpa using active)]
  have number : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have full : ¬ (word n = 0) := fun zero => by
    rw [zero] at number
    simp at number
    omega
  rv_window text ex
  rw [ite_eq_right (by simpa [Btcd.RiscV.put_apply, count] using full)]
  rv_window text ex
  split
  · rv_window text ex
    split
    · rv_window text ex
      split
      · rv_until text ex 1852
        exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, list, count,
        (prefix_nine ‹_› ‹_› ‹_›).trans (congrArg prefixWord count)⟩
      · rv_window text ex
        rv_until text ex 1852
        exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, list, count,
        (prefix_five ‹_› ‹_› ‹_›).trans (congrArg prefixWord count)⟩
    · rv_window text ex
      rv_until text ex 1852
      exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, list, count,
        (prefix_three ‹_› ‹_›).trans (congrArg prefixWord count)⟩
  · rv_window text ex
    rv_until text ex 1852
    exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, list, count,
        (prefix_one ‹_›).trans (congrArg prefixWord count)⟩

/-- A small number is not negative as a signed word. -/
private theorem signed {k : Nat} (small : k < 2 ^ 63) : (word k).toInt = k := by
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]

/-- The loop adds up the lengths of the items and the sizes of these lengths. -/
theorem lengthsLoop (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (list : Span p.readable wit (24 * n)) (aligned : wit.toNat % 8 = 0) (few : n < 2 ^ 60) :
    ∀ (left j : Nat) (r : Nat → Word), j + left = n → r 5 = 253 → r 8 = word j →
      r 11 = wit + word (24 * j) → r 12 = word n → r 6 = x + rowsWeight m wit j →
      CheckedArrives p ⟨verify + 1852, r, m⟩ fun t =>
        t.pc = verify + 1904 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
          t.regs 6 = x + rowsWeight m wit n := by
  intro left
  induction left with
  | zero =>
    intro j r total a5 a8 a11 a12 a6
    obtain rfl : j = n := by omega
    rv_window mapped ex
    simp only [a8, a12]
    rw [ite_eq_left (by simp)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, a6⟩
  | succ left ih =>
    intro j r total a5 a8 a11 a12 a6
    have access : DataAccess p.readable (wit + word (24 * j) + 8) 8 := by
      refine Spend.rvSlot (n := 8) (list.field (24 * j) 24 (by omega)) ?_ (by decide) (by decide)
        (by decide)
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have more (q : Nat → Word) (q2 : q 2 = r 2) (q27 : q 27 = r 27) (q5 : q 5 = 253)
        (q8 : q 8 = word j + 1) (q11 : q 11 = wit + (word (24 * j) + 24)) (q12 : q 12 = word n)
        (k : Word) (hk : k = prefixWord (readLE m (wit + word (24 * j) + 8) 8))
        (q6 : q 6 = k + (r 6 + readLE m (wit + word (24 * j) + 8) 8)) :
        CheckedArrives p ⟨verify + 1852, q, m⟩ fun t =>
          t.pc = verify + 1904 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
            t.regs 6 = x + rowsWeight m wit n := by
      rw [← q2, ← q27]
      refine ih (j + 1) q (by omega) q5 ?_ ?_ q12 (by
        rw [q6, hk, a6, rowsWeight]
        ac_rfl)
      · rw [q8, word, word, BitVec.ofNat_add]
        rfl
      · rw [q11, word, word, show 24 * (j + 1) = 24 * j + 24 by omega, BitVec.ofNat_add]
        rfl
    simp only [BitVec.ofNat_eq_ofNat] at access more
    rv_window mapped ex
    simp only [a8, a12]
    rw [ite_eq_right (by
      simp only [decide_eq_true_eq]
      rw [signed (by omega), signed (by omega)]
      omega)]
    rv_window mapped ex
    simp only [a11, BitVec.ofNat_eq_ofNat, a5]
    refine ⟨access, ?_⟩
    generalize readLE m (wit + word (24 * j) + 8#64) 8 = size at more ⊢
    split
    · rv_window mapped ex
      split
      · rv_window mapped ex
        split
        · rv_window mapped ex
          rv_until mapped ex 1852
          exact more _ rfl rfl a5 (congrArg (· + 1) a8) rfl a12 _ (prefix_nine ‹_› ‹_› ‹_›) rfl
        · rv_window mapped ex
          rv_until mapped ex 1852
          exact more _ rfl rfl a5 (congrArg (· + 1) a8) rfl a12 _ (prefix_five ‹_› ‹_› ‹_›) rfl
      · rv_window mapped ex
        rv_until mapped ex 1852
        exact more _ rfl rfl a5 (congrArg (· + 1) a8) rfl a12 _ (prefix_three ‹_› ‹_›) rfl
    · rv_window mapped ex
      rv_until mapped ex 1852
      exact more _ rfl rfl a5 (congrArg (· + 1) a8) rfl a12 _ (prefix_one ‹_›) rfl

/-- The function saves the size and asks for the Taproot data of the engine. -/
theorem keyObject (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 1904) l 0 s)
    (avoid : Avoid l [(148, 4)] 424) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64NewObjectTrampolineBase
          ((148, 4, s.regs 6 + 50 &&& 0xffffffff) :: l) 0 u ∧
        u.regs 1 = verify + 1922 ∧ u.regs 10 = GoType.context.base := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 148 4 avoid (by decide) (by decide) (fun _ => slot_four _ _ _)
    fun m0 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread,
    seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
