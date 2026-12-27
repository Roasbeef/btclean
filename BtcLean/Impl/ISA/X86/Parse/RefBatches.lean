import BtcLean.Impl.ISA.X86.Parse.RefBatch
import BtcLean.Impl.ISA.X86.Parse.RefReserve

/-!
  # All batches of transactions on x86-64

  Checked claims:
  * `refBatches`: the loop reads all transactions, or the function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (Room WitnessAllowed scriptRoom sizeLimit streamLimit word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n k c goal all : Nat} {bs rest : List UInt8} {xs : List Tx} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The function has read all transactions, or the decoder has refused one. -/
def RefsRead (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, RefsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs 0 rest t.mem ∧
    c + 3 * rest.length ≤ 3 * bs.length + 2 * n ∧ t.pc = coreAMD64ReadTxsBase + 752#64 ∧
    t.fsBase = fs ∧ t.regs 4 = r 4 - 88#64 ∧ Forward t.regs) ∨
  (decodeElems (α := Tx) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the transaction `goal`. -/
theorem refBatches (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m) (whole : Room H m all)
    (enough : 4 * bs.length + 200 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : RefsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs k rest heap)
    (allow : WitnessAllowed (user p) (r 7) heap)
    (paid : c + 3 * rest.length ≤ 3 * bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 312500 ∨ goal = n ∧ n ≤ xs.length + 312500)
    (regs : RefRegs r h n goal u) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 203#64, u, g, heap, fs⟩
      (RefsRead p lib H fs kind v l r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u g heap goal with
  | _ gap ih => ?_
  have less := s.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (16 * goal) = (16 * goal + 8191) / 65536 + 1 := rfl
  have ⟨guard, guardFixed, keep, bytes, _⟩ := s.env.host
  refine ((refReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.since (by omega)) regs).frozen keep).bind fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, u1, g1, m1, seg⟩ := t
  obtain ⟨e, s1, at_, tls, regs1, u3⟩ := done
  dsimp only at s1 at_ tls regs1 u3 same
  subst at_ seg
  have allow1 := s.flag s1 site owns allow same
  clear same
  refine ((refBatch (most := c + units (16 * goal) + 3 * rest.length) site owns whole (by omega)
    le_rfl few s1 allow1 le_rfl more regs1 u3).frozen keep).bind fun t ⟨done, same⟩ => ?_
  obtain ⟨pc, u2, g2, m2, seg2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, allow2, at_, tls, regs2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 allow2 at_ tls regs2 same
  subst at_ count seg2
  clear same
  have env := s2.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have less2 := s2.progress.less
  have total := s2.progress.count
  have ⟨w4, w12, w14, w5, w13, df⟩ := regs2
  have code' := code .readTxs
  x_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2, by omega, rfl, rfl, by x_fact, by x_fact⟩)
  have big : ys.length = xs.length + 312500 := by omega
  x_run code' 203
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  have next (goal : Nat) (more : ys.length < goal) (few : goal ≤ n)
      (step : goal = ys.length + 312500 ∨ goal = n ∧ n ≤ ys.length + 312500)
      (w : Nat → Word) (g : Flags) (regs : RefRegs r h n goal w) :
      Leads p lib ⟨coreAMD64ReadTxsBase + 203#64, w, g, m2, fs⟩
        (RefsRead p lib H fs kind v l r m a b h size n bs) :=
    ih (n - ys.length) (by omega) (goal := goal) s2 allow2 (by omega) more few step regs
      (by omega)
  by_cases last : n < ys.length + 312500
  · rw [ite_eq_left last, toNat_small (by omega), ite_eq_left (by omega)]
    refine next n (by omega) le_rfl (.inr ⟨rfl, by omega⟩) _ _ ?_
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · rw [ite_eq_right last, toNat_small (by omega), ite_eq_left (by omega)]
    refine next (ys.length + 312500) (by omega) (by omega) (.inl rfl) _ _ ?_
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
