import BtcLean.Impl.ISA.RV64.Parse.InputReserve

/-!
  # All batches of Core's input reader on RV64

  Checked claims:
  * `inputBatches`: the function reads all inputs, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n k c goal all : Nat} {bs rest : List UInt8} {xs : List TxIn} {m heap : Memory}
  {r u : Nat → Word}

/-- The function has read all inputs, or the decoder has refused an input. -/
def InputsRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, InputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs 0 rest t.mem ∧
    c + rest.length ≤ bs.length + 2 * n ∧ t.pc = coreRV64ReadInputsBase + 1504#64 ∧
    t.regs 2 = r 2 - 176#64 ∧ Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := TxIn) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the input `goal`. -/
theorem inputBatches (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m) (whole : Room H m all)
    (enough : 2 * bs.length + 100 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : InputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (paid : c + rest.length ≤ bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 48076 ∨ goal = n ∧ n ≤ xs.length + 48076)
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 182#64, u, heap⟩
      (InputsRead p lib H cell kind v r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u heap goal with
  | _ gap ih => ?_
  have less := s.1.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (104 * goal) = (104 * goal + 8191) / 65536 + 1 := rfl
  refine (inputReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.1.since (by omega)) regs).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨e, s1, at_, regs1, u27⟩ := done
  dsimp only at s1 at_ regs1 u27
  subst at_
  refine (inputBatch (most := c + units (104 * goal) + rest.length) site owns whole (by omega)
    le_rfl few s1 le_rfl more regs1 u27).bind fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, regs2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ regs2
  subst at_ count
  have env := s2.1.env
  have ⟨host, fail, heaps, code, known, _, most, _, _⟩ := env
  have ⟨⟨shown, fixed, value⟩, _, _⟩ := most.words
  have less2 := s2.1.progress.less
  have total := s2.1.progress.count
  have ⟨w2, w8, w9, w19, w20, w21, w23, kept⟩ := regs2
  have count := s2.2
  have stack := site.stack
  have code' := code .readInputs
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2, by omega, rfl, by rv_fact, by
      dsimp only
      rv_keeps⟩)
  have big : ys.length = xs.length + 48076 := by omega
  rv_run code'
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun last => ?_
  · rv_run code' 182
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := ys.length + 48076) s2 (by omega) (by omega)
        full (.inl rfl) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩
    · rw [toNat_small (by omega)]
      omega
  · rv_run code' 182
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := n) s2 (by omega) (by omega)
        le_rfl (.inr ⟨rfl, by omega⟩) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩
    · rw [toNat_small (by omega)]
      omega

end BtcLean.Impl.ISA.RV64.Parse
