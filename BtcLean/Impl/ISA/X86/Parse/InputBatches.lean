import BtcLean.Impl.ISA.X86.Parse.InputReserve

/-!
  # All batches of Core's input reader on x86-64

  Checked claims:
  * `inputBatches`: the function reads all inputs, or the decoder of the
    specification refuses one of them.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word)
open BtcLean.Impl.ISA.RV64.Parse (Room scriptRoom sizeLimit streamLimit word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n k c goal all : Nat} {bs rest : List UInt8} {xs : List TxIn} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The function has read all inputs, or the decoder has refused an input. -/
def InputsRead (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, InputsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs 0 rest t.mem ∧
    c + rest.length ≤ bs.length + 2 * n ∧ t.pc = coreAMD64ReadInputsBase + 1255#64 ∧
    t.fsBase = fs ∧ t.regs 4 = r 4 - 136#64 ∧ Forward t.regs) ∨
  (decodeElems (α := TxIn) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the input `goal`. -/
theorem inputBatches (site : ReaderSite p r l a b h size 4504 4512 24)
    (owns : ReaderOwns H r a b h size 4504 4512 24 m) (whole : Room H m all)
    (enough : 2 * bs.length + 100 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : InputsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs k rest heap)
    (paid : c + rest.length ≤ bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 48076 ∨ goal = n ∧ n ≤ xs.length + 48076)
    (regs : InputRegs r h n goal u) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 216#64, u, g, heap, fs⟩
      (InputsRead p lib H fs kind v l r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u g heap goal with
  | _ gap ih => ?_
  have less := s.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (104 * goal) = (104 * goal + 8191) / 65536 + 1 := rfl
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.stop
  have code' := code .readInputs
  x_run code'
  rw [add_sub_cancel_word, input_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  refine (inputReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.since (by omega))
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    (by x_fact)).bind fun t done => ?_
  obtain ⟨pc, u1, g1, m1, seg⟩ := t
  obtain ⟨e, s1, at_, tls, regs1, u6, u16, u17⟩ := done
  dsimp only at s1 at_ tls regs1 u6 u16 u17
  subst at_ seg
  refine (inputBatch (most := c + units (104 * goal) + rest.length) site owns whole (by omega)
    le_rfl few s1 le_rfl more regs1 u6 u16 u17).bind fun t done => ?_
  obtain ⟨pc, u2, g2, m2, seg2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, tls, regs2, u216, u217⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ tls regs2 u216 u217
  subst at_ count seg2
  have env := s2.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have less2 := s2.progress.less
  have total := s2.progress.count
  have ⟨w4, w13, w3, w5, w12, w15, wdf⟩ := regs2
  have code' := code .readInputs
  x_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2, by omega, rfl, rfl, by x_fact, by x_fact⟩)
  have big : ys.length = xs.length + 48076 := by omega
  x_run code' 216
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  have next (goal : Nat) (more : ys.length < goal) (few : goal ≤ n)
      (step : goal = ys.length + 48076 ∨ goal = n ∧ n ≤ ys.length + 48076)
      (w : Nat → Word) (g : Flags) (regs : InputRegs r h n goal w) :
      Leads p lib ⟨coreAMD64ReadInputsBase + 216#64, w, g, m2, fs⟩
        (InputsRead p lib H fs kind v l r m a b h size n bs) :=
    ih (n - ys.length) (by omega) (goal := goal) s2 (by omega) more few step regs (by omega)
  by_cases last : n < ys.length + 48076
  · rw [ite_eq_left last, toNat_small (by omega), ite_eq_left (by omega)]
    refine next n (by omega) le_rfl (.inr ⟨rfl, by omega⟩) _ _ ?_
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · rw [ite_eq_right last, toNat_small (by omega), ite_eq_left (by omega)]
    refine next (ys.length + 48076) (by omega) (by omega) (.inl rfl) _ _ ?_
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
