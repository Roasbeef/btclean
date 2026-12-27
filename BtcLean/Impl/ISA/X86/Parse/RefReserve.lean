import BtcLean.Impl.ISA.X86.Parse.OutputReserve
import BtcLean.Impl.ISA.X86.Parse.RefDrop
import BtcLean.Impl.ISA.X86.Parse.RefShift

/-!
  # A new block of shared pointers on x86-64

  At the start of a batch the block is full. The reader asks for a block for the
  whole batch, moves the pointers and returns the old block.

  Checked claims:
  * `refReserve`: the reader is ready to read the first transaction of the batch.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word keeps_copy offsets_ne taken_part
  unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (Room RowBlock ref_count)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List Tx}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The function is ready to read the next transaction of the batch. -/
def RefReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, RefsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (16 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadTxsBase + 240#64 ∧ t.fsBase = fs ∧
    RefRegs r h n goal t.regs ∧ t.regs 3 = e + BitVec.ofNat 64 (16 * xs.length)

/-- The number of pointers that the loop moves. -/
theorem ref_moved (d : Word) {len : Nat} (pos : 0 < len) (small : 16 * len < 2 ^ 63) :
    (d + (BitVec.ofNat 64 (16 * len) + 18446744073709551600#64) - d) >>> 4 + 1#64 =
      BitVec.ofNat 64 len := by
  have step : BitVec.ofNat 64 (16 * len) = BitVec.ofNat 64 (16 * (len - 1)) + 16#64 := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [add_sub_cancel_word, step, BitVec.add_assoc,
    show (16#64 : Word) + 18446744073709551600#64 = 0#64 from rfl, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_small (by omega), toNat_small (by omega),
    Nat.shiftRight_eq_div_pow, toNat_small (by omega)]
  omega

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem refTest (site : ReaderSite p r l a b h size 5016 5024 24) (more : xs.length < goal)
    (small : 16 * goal < 2 ^ 63) (t : State)
    (s : RefGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (RefReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, g, heap, seg⟩ := t
  obtain ⟨e, s, at_, tls, regs, u8, u3, u1⟩ := s
  dsimp only at s at_ tls regs u8 u3 u1
  subst at_ tls
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have stop : readLE heap (h + 16#64) 8 = e + BitVec.ofNat 64 (16 * goal) := s.stop
  have low : e.toNat + 16 * goal < 2 ^ 63 := s.block.low
  have code' := code .readTxs
  have ends : ¬e + BitVec.ofNat 64 (16 * xs.length) = e + BitVec.ofNat 64 (16 * goal) :=
    fun same => s.more more (by decide) same.symm
  x_run code' 240
  rw [ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code' 240
  rw [ite_eq_right ends]
  exact .done ⟨e, s, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The code before the first transaction of a batch. The block is full. -/
theorem refReserve (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m)
    (s : RefsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 16 * goal ≤ largeLimit)
    (room : Room H heap (units (16 * goal))) (regs : RefRegs r h n goal u) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 203#64, u, g, heap, fs⟩
      (RefReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := s.stop
  have bound : 16 * goal ≤ 268435456 := small
  have code' := code .readTxs
  x_run code'
  rw [add_sub_cancel_word, ref_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code'
  rw [show BitVec.ofNat 64 goal <<< 4 = BitVec.ofNat 64 (16 * goal) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega]
  have some : 0 < 16 * goal := by omega
  have got : H.Owned heap (r 4 - 5016#64) 4952 :=
    taken_part (s.since.owned owns.stack) (by region)
  refine leads_since (H := H) (S := [(r 4 - 5016#64, 4952)]) (by simpa using got)
    (by region) fun now => ?_
  x_heap (leads_new (n := 16 * goal) heaps (small := small) (some := some)
    (room := (room.still now).less le_rfl)) with q m1 same keeps grant
  rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by x_fact] at grant
  have grant0 := grant
  have grant := grant_after (m := heap) (T := [(r 4 - 5016#64, 4952)]) (by region)
    (by simpa using got) grant
    (by simpa using by region)
  have new := unused_grant grant
  have header := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
  have first1 : readLE m1 h 8 = d := by x_fact
  have last1 : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (16 * xs.length) := by x_fact
  have spill : readLE m1 (r 4 - 88#64) 8 = BitVec.ofNat 64 (16 * xs.length) := by
    have kept := keeps_copy grant0.keeps (now.owned (taken_part (s.since.owned owns.stack)
      (by region : Part (r 4 - 88#64, 8) (r 4 - 5016#64, 5024)))) (by simpa using by region)
    x_fact
  clear now
  have code' := code .readTxs
  x_run code' 672 728
  have low : d.toNat + 16 * xs.length < 2 ^ 63 := s.block.low
  refine leads_branch (fun same => ?_) fun ne => ?_
  · have none : xs.length = 0 := by
      rcases Nat.eq_zero_or_pos xs.length with zero | pos
      · exact zero
      have ends := offsets_ne (b := d) (o := 0) (q := 16 * xs.length) (by omega) (by omega)
      rw [BitVec.add_zero] at ends
      exact absurd same.symm ends
    have null : d = 0#64 := by
      rcases s.block.live with ⟨_, zero⟩ | ⟨pos, _⟩
      · exact zero
      · change 0 < 16 * xs.length at pos
        omega
    x_run code' 728
    rw [ite_eq_left null]
    refine (refHeader (gone := []) (m3 := m1) site owns s le_rfl more env grant .refl
      (by rw [none]; exact copy_zero) (by simp) .refl ?_ ?_ ?_ ?_).bind
      (refTest site more (by omega))
    · exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    all_goals x_fact
  · have len : xs.length ≠ 0 := fun none => ne (by rw [none]; simp)
    have source := s.block.owned.toShown
    have target := (RowBlock.granted (fun x own => user_low own) s.since grant some).owned
    have apart := new.apart s.block.taken
    have code' := code .readTxs
    x_run code' 672
    have loop (w : Nat → Word) (f : Flags) (w0 : w 0 = 0#64) (w1 : w 1 = q 0) (w9 : w 9 = d)
        (w6 : w 6 = 0#64) (w7 : w 7 = BitVec.ofNat 64 xs.length) (dfw : Forward w)
        (w4 : w 4 = r 4 - 88#64) (w12 : w 12 = r 7) (w14 : w 14 = h)
        (w5 : w 5 = BitVec.ofNat 64 goal) (w13 : w 13 = BitVec.ofNat 64 n)
        (w15 : w 15 = BitVec.ofNat 64 (16 * goal))
        (w8 : w 8 = BitVec.ofNat 64 (16 * xs.length)) :
        Leads p lib ⟨coreAMD64ReadTxsBase + 672#64, w, f, m1, fs⟩
          (RefReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
      refine (refShift (n := xs.length) (cap := goal) (b := d) (c := q 0) (start := m1) (u0 := w)
        (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart .refl
        (by simpa using copy_zero) (by simpa using w0) w1 w9 w6 w7 (fun _ _ => rfl) dfw).bind
        fun t done => ?_
      obtain ⟨pc, u1, g1, m2, seg⟩ := t
      obtain ⟨at_, tls, shift, copied, held, df', env⟩ := done
      dsimp only at at_ tls shift copied held df' env
      subst at_ tls
      refine (refDrop site owns s le_rfl more env grant shift copied
        ⟨(held 4 (by decide)).trans w4, (held 12 (by decide)).trans w12,
          (held 14 (by decide)).trans w14, (held 5 (by decide)).trans w5,
          (held 13 (by decide)).trans w13, df'⟩ ((held 9 (by decide)).trans w9)
        ((held 15 (by decide)).trans w15) ((held 1 (by decide)).trans w1)
        ((held 8 (by decide)).trans w8) (by omega)).bind (refTest site more (by omega))
    refine loop _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · simp only [↓readPut]
      exact ref_moved d (by omega) (by omega)
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Parse
