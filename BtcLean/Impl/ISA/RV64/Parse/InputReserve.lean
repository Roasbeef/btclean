import BtcLean.Impl.ISA.RV64.Parse.InputDrop
import BtcLean.Impl.ISA.RV64.Parse.RowsStill

/-!
  # The start of a batch in Core's input reader on RV64

  Checked claims:
  * `inputReserve`: the function gets a block for the inputs of the next batch
    and moves the inputs that it has read into it.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxIn}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The function is ready to read the next input of the batch. -/
def InputReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, InputsAt p lib H cell kind v r m a b h size n bs e goal (c + units (104 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadInputsBase + 226#64 ∧ InputRegs r h goal t.regs ∧
    t.regs 27 = e + BitVec.ofNat 64 (104 * xs.length)

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem inputTest (more : xs.length < goal) (small : 104 * goal < 2 ^ 63) (t : State)
    (s : InputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (InputReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨e, s, at_, regs, u16, u27⟩ := s
  dsimp only at s at_ regs u16 u27
  subst at_
  have env := s.1.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  have code' := code .readInputs
  rv_run code' 226
  rw [input_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  rv_run code' 226
  exact .done ⟨e, s, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The move behind the request. The block for `goal` inputs is at `e`. -/
theorem inputMove (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (s : RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n bs d xs.length c xs
      k rest heap)
    (more : xs.length < goal) (env : ParseHost p lib H cell kind v m1)
    (grant : H.Grant [(r 2 - 4624#64, 4504)] heap m1 (104 * goal) e)
    (count : readLE m1 (r 2 - 152#64) 8 = BitVec.ofNat 64 n)
    (length : readLE m1 (r 2 - 168#64) 8 = BitVec.ofNat 64 (104 * xs.length))
    (first : readLE m1 h 8 = d)
    (last : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length))
    (stop : readLE m1 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length))
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64)) (u10 : u 10 = e)
    (u18 : u 18 = BitVec.ofNat 64 (104 * goal)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 1270#64, u, m1⟩
      (InputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  have low : d.toNat + 104 * xs.length < 2 ^ 63 := s.block.low
  have new := unused_grant grant
  have some : 0 < 104 * goal := by omega
  have code' := code .readInputs
  rv_run code'
  by_cases none : xs.length = 0
  · rw [ite_eq_left (by rw [none]; simp)]
    have empty : d = 0#64 := s.block.live.elim (·.2) fun live => by
      have : 0 < 104 * xs.length := live.1
      omega
    rv_run code'
    refine leads_branch (fun _ => ?_) fun no => absurd (by rw [empty, none]; rfl) no
    exact inputHeader (gone := []) site owns s le_rfl more env grant .refl
      (fun i lt => by omega) (by simp) .refl count
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
        rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
  · have ends := offsets_ne (b := d) (o := 0) (q := 104 * xs.length) (by omega) (by omega)
    rw [BitVec.add_zero] at ends
    rw [ite_eq_right ends]
    rv_run code' 1304
    have target := (RowBlock.granted env.low s.since grant some).owned
    have apart := new.apart s.block.taken
    have offStack : Apart (d, 104 * xs.length) (r 2 - 4624#64, 4624) := s.block.apart owns.stack
    have offHeader : Apart (d, 104 * xs.length) (h, 24) := s.block.apart owns.object
    have offStack' := new.apart (s.since.owned owns.stack)
    have offHeader' := new.apart (s.since.owned owns.object)
    refine (inputShift (n := xs.length) (cap := goal) (b := d) (c := e) (start := m1)
      (xs.length - 1) (i := 0) (by omega) env s.block.owned target more.le (by omega) apart .refl
      (fun j no => absurd no (Nat.not_lt_zero _)) (by simp only [↓readPut]; simp)
      (by simp only [↓readPut]; simp) (by rv_fact) (by rv_fact)
      fun _ _ => rfl).bind fun t done => ?_
    obtain ⟨pc, w, m2⟩ := t
    obtain ⟨at_, shift, moved, held, env⟩ := done
    dsimp only at at_ shift moved held env
    subst at_
    change Keeps [2, 3, 4, 8, 9, 16, 18, 19, 21, 23, 24, 25, 26] w _ at held
    have header := changes_copy shift (a := h) (n := 24) (by simpa using ⟨offHeader', offHeader⟩)
    have locals := changes_copy shift (a := r 2 - 168#64) (n := 24)
      (by simpa using ⟨by region, by region⟩)
    refine (inputDrop site owns s le_rfl more env grant shift moved (by rv_fact) (by rv_fact)
      (by rv_fact)
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact))

set_option maxRecDepth 65536 in
/-- The code before the first input of a batch. The block is full. -/
theorem inputReserve (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (s : InputsAt p lib H cell kind v r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 104 * goal ≤ largeLimit)
    (room : Room H heap (units (104 * goal)))
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 182#64, u, heap⟩
      (InputReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  obtain ⟨s, count⟩ := s
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.stop
  have bound : 104 * goal ≤ 268435456 := small
  have code' := code .readInputs
  rv_run code'
  rw [add_sub_cancel_word, input_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  rv_run code'
  have size : BitVec.ofNat 64 goal * 104#64 = BitVec.ofNat 64 (104 * goal) := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  rw [size]
  have some : 0 < 104 * goal := by omega
  have mine := s.since.owned owns.stack
  refine leads_pause (known := fun out => Changes [(r 2 - 168#64, 8)] heap out ∧
    readLE out (r 2 - 168#64) 8 = BitVec.ofNat 64 (104 * xs.length) ∧
    readLE out (r 2 - 152#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, env⟩ fun m0 ⟨stores, length, count, env⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using taken_part mine (by region))
  have s0 := s.still site owns rfl (by decide) le_rfl env (step.parts (by simpa using by region))
  rv_heap (leads_new (n := 104 * goal) heaps (room := room.still step)) with q m1 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have grant := grant_parts (T := [(r 2 - 4624#64, 4504)]) ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    (by simpa using by region)
  have header := keeps_copy keeps (s0.since.owned owns.object) (by simpa using by region)
  have locals := keeps_copy keeps (taken_part (s0.since.owned owns.stack) (b := r 2 - 168#64)
    (k := 24) (by region)) (by simpa using by region)
  have first : readLE m0 h 8 = d := s0.first
  have last : readLE m0 (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s0.last
  have stop : readLE m0 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s0.stop
  exact (inputMove site owns s0 more env grant (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact)
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ (by rv_fact) (by rv_fact)).bind (inputTest more (by omega))

end BtcLean.Impl.ISA.RV64.Parse
