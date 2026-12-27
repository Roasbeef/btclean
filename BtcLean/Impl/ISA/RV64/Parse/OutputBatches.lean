import BtcLean.Impl.ISA.RV64.Parse.OutputReserve

/-!
  # All batches of Core's output reader on RV64

  Checked claims:
  * `outputBatches`: the function reads all outputs, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n k c goal all : Nat} {bs rest : List UInt8} {xs : List TxOut} {m heap : Memory}
  {r u : Nat → Word}

/-- The function has read all outputs, or the decoder has refused an output. -/
def OutputsRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, OutputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs 0 rest t.mem ∧
    c + rest.length ≤ bs.length + 2 * n ∧ t.pc = coreRV64ReadOutputsBase + 900#64 ∧
    t.regs 2 = r 2 - 144#64 ∧ Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := TxOut) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the output `goal`. -/
theorem outputBatches (site : ReaderSite p r a b h size 4592 24)
    (owns : ReaderOwns H r a b h size 4592 24 m) (whole : Room H m all)
    (enough : 2 * bs.length + 100 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : OutputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (paid : c + rest.length ≤ bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 125000 ∨ goal = n ∧ n ≤ xs.length + 125000)
    (regs : OutputRegs r h n goal (put u 20 18446744073709551607#64)) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 140#64, u, heap⟩
      (OutputsRead p lib H cell kind v r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u heap goal with
  | _ gap ih => ?_
  have less := s.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (40 * goal) = (40 * goal + 8191) / 65536 + 1 := rfl
  refine (outputReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.since (by omega)) regs).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨e, s1, at_, regs1, u27⟩ := done
  dsimp only at s1 at_ regs1 u27
  subst at_
  refine (outputBatch (most := c + units (40 * goal) + rest.length) site owns whole (by omega) le_rfl
    few s1 le_rfl more regs1 u27).bind fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, regs2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ regs2
  subst at_ count
  have env := s2.env
  have ⟨host, fail, heaps, code, known, _, most, _, _⟩ := env
  have ⟨_, ⟨shown, fixed, value⟩, _⟩ := most.words
  have less2 := s2.progress.less
  have total := s2.progress.count
  have ⟨w2, w8, w9, w18, w19, w20, w21, w22, w26, kept⟩ := regs2
  have code' := code .readOutputs
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2, by omega, rfl, w2, kept⟩)
  have big : ys.length = xs.length + 125000 := by omega
  rv_run code'
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun last => ?_
  · rv_run code' 140
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := ys.length + 125000) s2 (by omega) (by omega)
        full (.inl rfl) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩
    · rw [toNat_small (by omega)]
      change _ ≤ 230584300921369395
      omega
  · rv_run code' 140
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := n) s2 (by omega) (by omega)
        le_rfl (.inr ⟨rfl, by omega⟩) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩
    · rw [toNat_small (by omega)]
      change _ ≤ 230584300921369395
      omega

end BtcLean.Impl.ISA.RV64.Parse
