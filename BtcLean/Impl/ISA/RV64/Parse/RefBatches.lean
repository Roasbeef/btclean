import BtcLean.Impl.ISA.RV64.Parse.RefBatch

/-!
  # All batches of Core's reader of a block's transactions on RV64

  Checked claims:
  * `refBatches`: the function reads all transactions, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n k c goal all : Nat} {bs rest : List UInt8} {xs : List Tx} {m heap : Memory}
  {r u : Nat → Word}

/-- The function has read all transactions, or the decoder has refused one. -/
def RefsRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, RefsAt p lib H cell kind v r m a b h size n bs d xs.length c xs 0 rest t.mem ∧
    c + 3 * rest.length ≤ 3 * bs.length + 2 * n ∧ t.pc = coreRV64ReadTxsBase + 532#64 ∧
    t.regs 2 = r 2 - 128#64 ∧ t.regs 24 = cell ∧ Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := Tx) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the transaction `goal`. -/
theorem refBatches (site : ReaderSite p r a b h size 5120 24)
    (owns : ReaderOwns H r a b h size 5120 24 m) (whole : Room H m all)
    (enough : 4 * bs.length + 200 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : RefsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (allow : WitnessAllowed p (r 10) heap)
    (paid : c + 3 * rest.length ≤ 3 * bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 312500 ∨ goal = n ∧ n ≤ xs.length + 312500)
    (regs : RefRegs r h cell n goal u) :
    Leads p lib ⟨coreRV64ReadTxsBase + 152#64, u, heap⟩
      (RefsRead p lib H cell kind v r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u heap goal with
  | _ gap ih => ?_
  have less := s.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (16 * goal) = (16 * goal + 8191) / 65536 + 1 := rfl
  refine ((refReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.since (by omega)) regs).frozen s.env.host.keep).bind fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨e, s1, at_, regs1, u8⟩ := done
  dsimp only at s1 at_ regs1 u8 same
  subst at_
  have allow1 := s.flag s1 site owns allow same
  clear same
  refine ((refBatch (most := c + units (16 * goal) + 3 * rest.length) site owns whole (by omega)
    le_rfl few s1 allow1 le_rfl more regs1 u8).frozen s1.env.host.keep).bind
    fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, u2, m2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, regs2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ regs2 same
  subst at_ count
  have allow2 := s1.flag s2 site owns allow1 same
  clear same
  have env := s2.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have less2 := s2.progress.less
  have total := s2.progress.count
  have ⟨w2, w9, w19, w20, w21, w22, w23, w24, kept⟩ := regs2
  have code' := code .readTxs
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2, by omega, rfl, w2, w24, kept⟩)
  have big : ys.length = xs.length + 312500 := by omega
  rv_run code'
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun last => ?_
  · rv_run code' 152
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := ys.length + 312500) s2 allow2 (by omega)
        (by omega) full (.inl rfl) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩
    · rw [toNat_small (by omega)]
      omega
  · rv_run code' 152
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · refine ih (n - ys.length) (by omega) (goal := n) s2 allow2 (by omega) (by omega)
        le_rfl (.inr ⟨rfl, by omega⟩) ?_ (by omega)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩
    · rw [toNat_small (by omega)]
      omega

end BtcLean.Impl.ISA.RV64.Parse
