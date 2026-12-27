import BtcLean.Impl.ISA.RV64.Parse.RefDrop
import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # The place for the next transactions of a block in Core on RV64

  Checked claims:
  * `refReserve`: the function requests a block for the whole batch and moves the
    shared pointers there.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List Tx}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The function is ready to read the next transaction of the batch. -/
def RefReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, RefsAt p lib H cell kind v r m a b h size n bs e goal (c + units (16 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadTxsBase + 176#64 ∧ RefRegs r h cell n goal t.regs ∧
    t.regs 8 = e + BitVec.ofNat 64 (16 * xs.length)

/-- The number of shared pointers between two addresses. -/
theorem ref_count {i : Nat} (small : 16 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (16 * i)).sshiftRight 4 = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small small, toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem refTest (site : ReaderSite p r a b h size 5120 24)
    (more : xs.length < goal) (small : 16 * goal < 2 ^ 63) (t : State)
    (s : RefGrown p lib H cell kind v r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (RefReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨e, s, at_, regs, u25, u8⟩ := s
  dsimp only at s at_ regs u25 u8
  subst at_
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have stop : readLE heap (h + 16#64) 8 = e + BitVec.ofNat 64 (16 * goal) := s.stop
  have low : e.toNat + 16 * goal < 2 ^ 63 := s.block.low
  have code' := code .readTxs
  have ends : ¬e + BitVec.ofNat 64 (16 * xs.length) = e + BitVec.ofNat 64 (16 * goal) :=
    fun same => s.more more (by decide) same.symm
  rv_run code' 176
  rw [ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  rv_run code' 176
  rw [ite_eq_right ends]
  exact .done ⟨e, s, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The code before the first transaction of a batch. The block is full. -/
theorem refReserve (site : ReaderSite p r a b h size 5120 24)
    (owns : ReaderOwns H r a b h size 5120 24 m)
    (s : RefsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 16 * goal ≤ largeLimit)
    (room : Room H heap (units (16 * goal))) (regs : RefRegs r h cell n goal u) :
    Leads p lib ⟨coreRV64ReadTxsBase + 152#64, u, heap⟩
      (RefReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := s.stop
  have bound : 16 * goal ≤ 268435456 := small
  have code' := code .readTxs
  rv_run code'
  rw [add_sub_cancel_word, ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  rv_run code'
  rw [show BitVec.ofNat 64 goal <<< 4 = BitVec.ofNat 64 (16 * goal) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega]
  have some : 0 < 16 * goal := by omega
  rv_heap (leads_new (n := 16 * goal) heaps) with q m1 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have grant := grant_parts (T := [(r 2 - 5120#64, 5000)]) ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    (by simpa using by region)
  have new := unused_grant grant
  have header := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
  have first1 : readLE m1 h 8 = d := by rv_fact
  have last1 : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := by rv_fact
  clear g1 g2 g3 g4 g5 g6 g7 g8 g9
  have code' := code .readTxs
  rv_run code'
  have low : d.toNat + 16 * xs.length < 2 ^ 63 := s.block.low
  obtain ⟨w, form⟩ : ∃ w, w = put (put (put (put (put q 18 (q 10)) 16
    (d + BitVec.ofNat 64 (16 * xs.length))) 15 d) 14 (q 10)) 11 d := ⟨_, rfl⟩
  have regs' : RefRegs r h cell n goal w := by
    subst form
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩
  have w11 : w 11 = d := by subst form; rv_fact
  have w26 : w 26 = BitVec.ofNat 64 (16 * goal) := by subst form; rv_fact
  have w18 : w 18 = q 10 := by subst form; rv_fact
  have w25 : w 25 = BitVec.ofNat 64 (16 * xs.length) := by subst form; rv_fact
  have w15 : w 15 = d := by subst form; rv_fact
  have w14 : w 14 = q 10 := by subst form; rv_fact
  have w16 : w 16 = d + BitVec.ofNat 64 (16 * xs.length) := by subst form; rv_fact
  rw [← form]
  clear form
  by_cases none : xs.length = 0
  · rw [ite_eq_left (by rw [none]; simp)]
    exact (refDrop site owns s le_rfl more env grant .refl (by rw [none]; exact copy_zero) regs'
      w11 w26 w18 w25).bind (refTest site more (by omega))
  · have ends := offsets_ne (b := d) (o := 0) (q := 16 * xs.length) (by omega) (by omega)
    rw [BitVec.add_zero] at ends
    rw [ite_eq_right ends]
    have source := s.block.owned.toShown
    have target := (RowBlock.granted env.low s.since grant some).owned
    have apart := new.apart s.block.taken
    refine (refShift (n := xs.length) (cap := goal) (b := d) (c := q 10) (start := m1) (u0 := w)
      (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart .refl
      (by simpa using copy_zero) (by simpa using w15) (by simpa using w14) w16
      fun _ _ => rfl).bind fun t done => ?_
    obtain ⟨pc, u1, m2⟩ := t
    obtain ⟨at_, shift, copied, held, env⟩ := done
    dsimp only at at_ shift copied held env
    subst at_
    change Keeps [2, 3, 4, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26] u1 w at held
    have ⟨w2, w9, w19, w20, w21, w22, w23, w24, wk⟩ := regs'
    exact (refDrop site owns s le_rfl more env grant shift copied
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact)).bind (refTest site more (by omega))

end BtcLean.Impl.ISA.RV64.Parse
