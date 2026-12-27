import BtcLean.Impl.ISA.RV64.Parse.OutputDrop

/-!
  # The start of a batch in Core's output reader on RV64

  Checked claims:
  * `outputReserve`: the function gets a block for the outputs of the next batch
    and moves the outputs that it has read into it.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxOut}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The function is ready to read the next output of the batch. -/
def OutputReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, OutputsAt p lib H cell kind v r m a b h size n bs e goal (c + units (40 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadOutputsBase + 184#64 ∧ OutputRegs r h n goal t.regs ∧
    t.regs 27 = e + BitVec.ofNat 64 (40 * xs.length)

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem outputTest (more : xs.length < goal) (small : 40 * goal < 2 ^ 63) (t : State)
    (s : OutputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (OutputReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨e, s, at_, regs, u25, u27⟩ := s
  dsimp only at s at_ regs u25 u27
  subst at_
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨u2, u8, u9, u18, u19, u21, u22, u26, kept⟩ := regs.held
  have code' := code .readOutputs
  rv_run code' 184
  rw [output_count (by omega), toNat_small (by omega), toNat_small (by omega),
    ite_eq_right (by omega)]
  exact .done ⟨e, s, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact⟩

/-- The size of the block. -/
theorem output_size (g : Nat) : (BitVec.ofNat 64 g <<< 2 + BitVec.ofNat 64 g) <<< 3 =
    BitVec.ofNat 64 (40 * g) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code before the first output of a batch. The block is full. -/
theorem outputReserve (site : ReaderSite p r a b h size 4592 24)
    (owns : ReaderOwns H r a b h size 4592 24 m)
    (s : OutputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 40 * goal ≤ largeLimit)
    (room : Room H heap (units (40 * goal)))
    (regs : OutputRegs r h n goal (put u 20 18446744073709551607#64)) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 140#64, u, heap⟩
      (OutputReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u21, u22, u26, kept⟩ := regs.held
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := s.stop
  have bound : 40 * goal ≤ 268435456 := small
  have code' := code .readOutputs
  rv_run code'
  rw [add_sub_cancel_word, output_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  rv_run code'
  rw [output_size]
  have some : 0 < 40 * goal := by omega
  rv_heap (leads_new (n := 40 * goal) heaps) with q m1 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have grant := grant_parts (T := [(r 2 - 4592#64, 4472)]) ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    (by simpa using by region)
  have new := unused_grant grant
  have header := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
  have first1 : readLE m1 h 8 = d := by rv_fact
  have last1 : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := by rv_fact
  clear g1 g2 g3 g4 g5 g6 g7 g8 g9
  have code' := code .readOutputs
  rv_run code'
  have low : d.toNat + 40 * xs.length < 2 ^ 63 := s.block.low
  obtain ⟨w, form⟩ : ∃ w, w = put (put (put (put (put q 31 (d + BitVec.ofNat 64 (40 * xs.length)))
    23 (q 10)) 16 (q 10)) 15 d) 11 d := ⟨_, rfl⟩
  have regs' : OutputRegs r h n goal (put w 20 18446744073709551607#64) := by
    subst form
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps⟩
  have w11 : w 11 = d := by subst form; rv_fact
  have w20 : w 20 = BitVec.ofNat 64 (40 * goal) := by subst form; rv_fact
  have w23 : w 23 = q 10 := by subst form; rv_fact
  have w25 : w 25 = BitVec.ofNat 64 (40 * xs.length) := by subst form; rv_fact
  have w15 : w 15 = d := by subst form; rv_fact
  have w16 : w 16 = q 10 := by subst form; rv_fact
  have w31 : w 31 = d + BitVec.ofNat 64 (40 * xs.length) := by subst form; rv_fact
  rw [← form]
  clear form
  by_cases none : xs.length = 0
  · rw [ite_eq_left (by rw [none]; simp)]
    exact (outputDrop site owns s le_rfl more env grant .refl (by rw [none]; exact copy_zero) regs'
      w11 w20 w23 w25).bind (outputTest more (by omega))
  · have ends := offsets_ne (b := d) (o := 0) (q := 40 * xs.length) (by omega) (by omega)
    rw [BitVec.add_zero] at ends
    rw [ite_eq_right ends]
    have source := s.block.owned.toShown
    have target := (RowBlock.granted env.low s.since grant some).owned
    have apart := new.apart s.block.taken
    refine (outputShift (n := xs.length) (cap := goal) (b := d) (c := q 10) (start := m1) (u0 := w)
      (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart .refl
      (by simpa using copy_zero) (by simpa using w15) (by simpa using w16) w31
      fun _ _ => rfl).bind fun t done => ?_
    obtain ⟨pc, u1, m2⟩ := t
    obtain ⟨at_, shift, copied, held, env⟩ := done
    dsimp only at at_ shift copied held env
    subst at_
    change Keeps [2, 3, 4, 8, 9, 11, 18, 19, 20, 21, 22, 23, 25, 26] u1 w at held
    have ⟨w2, w8, w9, w18, w19, w21, w22, w26, wk⟩ := regs'.held
    exact (outputDrop site owns s le_rfl more env grant shift copied
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact)).bind (outputTest more (by omega))

end BtcLean.Impl.ISA.RV64.Parse
