import BtcLean.Impl.ISA.X86.Parse.OutputDrop
import BtcLean.Impl.ISA.X86.Parse.OutputShift

/-!
  # The start of a batch in Core's output reader on x86-64

  Checked claims:
  * `outputReserve`: the function gets a block for the outputs of the next batch
    and moves the outputs that it has read into it.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word keeps_copy offsets_ne taken_part
  unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (Room RowBlock output_count)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxOut}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The function is ready to read the next output of the batch. -/
def OutputReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, OutputsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (40 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadOutputsBase + 208#64 ∧ t.fsBase = fs ∧
    OutputRegs r h n goal t.regs ∧ t.regs 6 = e + BitVec.ofNat 64 (40 * xs.length)

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem outputTest (more : xs.length < goal) (small : 40 * goal < 2 ^ 63) (t : State)
    (s : OutputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (OutputReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, g, heap, seg⟩ := t
  obtain ⟨e, s, at_, tls, regs, u8, u6⟩ := s
  dsimp only at s at_ tls regs u8 u6
  subst at_ tls
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have code' := code .readOutputs
  x_run code' 208
  rw [output_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => absurd more (by omega)) fun _ => ?_
  x_run code' 208
  exact .done ⟨e, s, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩, by x_fact⟩

/-- The size of the block. -/
theorem output_size (g : Nat) : (BitVec.ofNat 64 g + BitVec.ofNat 64 g <<< 2) <<< 3 =
    BitVec.ofNat 64 (40 * g) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code before the first output of a batch. The block is full. -/
theorem outputReserve (site : ReaderSite p r l a b h size 4472 4480 24)
    (owns : ReaderOwns H r a b h size 4472 4480 24 m)
    (s : OutputsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 40 * goal ≤ largeLimit)
    (room : Room H heap (units (40 * goal))) (regs : OutputRegs r h n goal u) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 144#64, u, g, heap, fs⟩
      (OutputReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := s.stop
  have bound : 40 * goal ≤ 268435456 := small
  have code' := code .readOutputs
  x_run code'
  rw [add_sub_cancel_word, output_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  x_run code'
  have some : 0 < 40 * goal := by omega
  have got : H.Owned heap (r 4 - 4472#64) 4408 :=
    taken_part (s.since.owned owns.stack) (by region)
  refine leads_since (H := H) (S := [(r 4 - 4472#64, 4408)]) (by simpa using got)
    (by region) fun now => ?_
  x_heap (leads_new (n := 40 * goal) heaps (small := small) (some := some)
    (size := by
      simp only [↓readPut]
      exact output_size goal)
    (room := (room.still now).less le_rfl)) with q m1 same keeps grant
  rw [show r 4 + 18446744073709547408#64 = r 4 - 4208#64 by x_fact] at grant
  have grant0 := grant
  have grant := grant_after (m := heap) (T := [(r 4 - 4472#64, 4408)]) (by region)
    (by simpa using got) grant
    (by simpa using by region)
  have new := unused_grant grant
  have header := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
  have first1 : readLE m1 h 8 = d := by x_fact
  have last1 : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (40 * xs.length) := by x_fact
  have spill : readLE m1 (r 4 - 104#64) 8 = BitVec.ofNat 64 (40 * xs.length) := by
    have kept := keeps_copy grant0.keeps (now.owned (taken_part (s.since.owned owns.stack)
      (by region : Part (r 4 - 104#64, 8) (r 4 - 4472#64, 4480)))) (by simpa using by region)
    x_fact
  clear now
  have code' := code .readOutputs
  x_run code' 600 644
  have low : d.toNat + 40 * xs.length < 2 ^ 63 := s.block.low
  obtain ⟨w, form⟩ : ∃ w, w = put (put (put (put (put (put q 10 (d + BitVec.ofNat 64
    (40 * xs.length))) 9 (q 0)) 8 (BitVec.ofNat 64 (40 * xs.length))) 7 d) 1 (q 0)) 0 d := ⟨_, rfl⟩
  have regs' : OutputRegs r h n goal w := by
    subst form
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  have w7 : w 7 = d := by subst form; x_fact
  have w15 : w 15 = BitVec.ofNat 64 (40 * goal) := by
    subst form
    x_fact
    exact output_size goal
  have w9 : w 9 = q 0 := by subst form; x_fact
  have w8 : w 8 = BitVec.ofNat 64 (40 * xs.length) := by subst form; x_fact
  have w0 : w 0 = d := by subst form; x_fact
  have w1 : w 1 = q 0 := by subst form; x_fact
  have w10 : w 10 = d + BitVec.ofNat 64 (40 * xs.length) := by subst form; x_fact
  rw [← form]
  clear form
  refine leads_branch (fun same => ?_) fun ne => ?_
  · have none : xs.length = 0 := by
      rcases Nat.eq_zero_or_pos xs.length with zero | pos
      · exact zero
      have ends := offsets_ne (b := d) (o := 0) (q := 40 * xs.length) (by omega) (by omega)
      rw [BitVec.add_zero] at ends
      exact absurd same.symm ends
    exact (outputDrop site owns s le_rfl more env grant .refl (by rw [none]; exact copy_zero) regs'
      w7 w15 w9 w8).bind (outputTest more (by omega))
  · have : xs.length ≠ 0 := fun none => ne (by rw [none]; simp)
    have source := s.block.owned.toShown
    have target := (RowBlock.granted (fun x own => user_low own) s.since grant some).owned
    have apart := new.apart s.block.taken
    have code' := code .readOutputs
    x_run code' 600
    refine (outputShift (n := xs.length) (cap := goal) (b := d) (c := q 0) (start := m1) (u0 := w)
      (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart .refl
      (by simpa using copy_zero) (by simpa using w0) (by simpa using w1) w10
      (fun _ _ => rfl) regs'.df).bind fun t done => ?_
    obtain ⟨pc, u1, g1, m2, seg⟩ := t
    obtain ⟨at_, tls, shift, copied, held, df', env⟩ := done
    dsimp only at at_ tls shift copied held df' env
    subst at_ tls
    have ⟨w4, w5, w3, w12, w13, w14, _⟩ := regs'
    exact (outputDrop site owns s le_rfl more env grant shift copied
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact) (by x_fact) (by x_fact)).bind (outputTest more (by omega))

end BtcLean.Impl.ISA.X86.Parse
