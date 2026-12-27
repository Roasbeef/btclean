import BtcLean.Impl.ISA.HeapGrantChanges
import BtcLean.Impl.ISA.X86.Parse.InputDrop

/-!
  # The start of a batch in Core's input reader on x86-64

  Checked claims:
  * `inputReserve`: the function gets a block for the inputs of the next batch
    and moves the inputs that it has read into it.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since changes_copy keeps_copy offsets_ne taken_part unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (Room RowBlock)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxIn}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The function is ready to read the next input of the batch. -/
def InputReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, InputsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (104 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadInputsBase + 280#64 ∧ t.fsBase = fs ∧
    InputRegs r h n goal t.regs ∧ t.regs 6 = e + BitVec.ofNat 64 (104 * xs.length) ∧
    t.regs 16 = 0#64 ∧ t.regs 17 = 0#64

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem inputTest (more : xs.length < goal) (small : 104 * goal < 2 ^ 63) (t : State)
    (s : InputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (InputReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, g, heap, seg⟩ := t
  obtain ⟨e, s, at_, tls, regs, u14, u6⟩ := s
  dsimp only at s at_ tls regs u14 u6
  subst at_ tls
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have code' := code .readInputs
  x_run code' 280
  rw [input_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun no => absurd more (by omega)) fun _ => ?_
  x_run code' 280
  exact .done ⟨e, s, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩, by x_fact, by x_fact, by x_fact⟩

/-- The size of the block. -/
theorem input_size (g : Nat) :
    (BitVec.ofNat 64 g + (BitVec.ofNat 64 g + BitVec.ofNat 64 g <<< 1) <<< 2) <<< 3 =
      BitVec.ofNat 64 (104 * g) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code before the first input of a batch. The block is full. -/
theorem inputReserve (site : ReaderSite p r l a b h size 4504 4512 24)
    (owns : ReaderOwns H r a b h size 4504 4512 24 m)
    (s : InputsAt p lib H fs kind v l r m a b h size n bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 104 * goal ≤ largeLimit)
    (room : Room H heap (units (104 * goal))) (regs : InputRegs r h n goal u)
    (u14 : u 14 = BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 968#64, u, g, heap, fs⟩
      (InputReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := s.stop
  have bound : 104 * goal ≤ 268435456 := small
  have code' := code .readInputs
  x_run code'
  have some : 0 < 104 * goal := by omega
  have got : H.Owned heap (r 4 - 4504#64) 4440 :=
    taken_part (s.since.owned owns.stack) (by region)
  refine leads_since (H := H) (S := [(r 4 - 4504#64, 4440)]) (by simpa using got)
    (by region) fun now => ?_
  x_heap (leads_new (n := 104 * goal) heaps (small := small) (some := some)
    (size := by
      simp only [↓readPut]
      exact input_size goal)
    (room := (room.still now).less le_rfl)) with q m1 same keeps grant
  rw [show r 4 + 18446744073709547376#64 = r 4 - 4240#64 by x_fact] at grant
  have grant0 := grant
  have grant := grant_after (m := heap) (T := [(r 4 - 4504#64, 4440)]) (by region)
    (by simpa using got) grant (by simpa using by region)
  have spill : readLE m1 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal) := by
    have kept := keeps_copy grant0.keeps (now.owned (taken_part (s.since.owned owns.stack)
      (by region : Part (r 4 - 96#64, 8) (r 4 - 4504#64, 4512)))) (by simpa using by region)
    x_fact
    exact input_size goal
  have last1 : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := by
    have copy := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
    x_fact
  have first1 : readLE m1 h 8 = d := by
    have copy := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
    x_fact
  have stop1 : readLE m1 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := by
    have copy := (Since.grant grant).copy (s.since.owned owns.object) (by simpa using by region)
    x_fact
  clear now
  have code' := code .readInputs
  x_run code' 1041 1179
  refine leads_pause (known := fun out => Changes [(r 4 - 104#64, 8)] m1 out ∧
    readLE out (r 4 - 104#64) 8 = q 0 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, env⟩ fun m2 ⟨stores, newPtr, env2⟩ => ?_
  have low : d.toNat + 104 * xs.length < 2 ^ 63 := s.block.low
  have got1 : H.Owned m1 (r 4 - 4504#64) 4440 := (Since.grant grant).owned got
  have inside : Part (r 4 - 104#64, 8) (r 4 - 4504#64, 4440) := by region
  have grant' : H.Grant [(r 4 - 4504#64, 4440)] heap m2 (104 * goal) (q 0) :=
    grant.changes stores (by simpa using taken_part got1 inside) (by simpa using .inr inside)
  have spill' : readLE m2 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal) := by x_fact
  have first2 : readLE m2 h 8 = d := by x_fact
  have stop2 : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := by x_fact
  have new := unused_grant grant'
  obtain ⟨w, form⟩ : ∃ w, w = put (put (put q 8 (d + BitVec.ofNat 64 (104 * xs.length))) 1 (q 0))
    0 d := ⟨_, rfl⟩
  have regs' : InputRegs r h n goal w := by
    subst form
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  have w14 : w 14 = BitVec.ofNat 64 (104 * xs.length) := by subst form; x_fact
  have w0 : w 0 = d := by subst form; x_fact
  have w1 : w 1 = q 0 := by subst form; x_fact
  have w8 : w 8 = d + BitVec.ofNat 64 (104 * xs.length) := by subst form; x_fact
  rw [← form]
  clear form
  refine leads_branch (fun same => ?_) fun ne => ?_
  · have none : xs.length = 0 := by
      rcases Nat.eq_zero_or_pos xs.length with zero | pos
      · exact zero
      have ends := offsets_ne (b := d) (o := 0) (q := 104 * xs.length) (by omega) (by omega)
      rw [BitVec.add_zero] at ends
      exact absurd same.symm ends
    have nil : d = 0#64 := by
      rcases s.block.live with ⟨_, nil⟩ | ⟨pos, _⟩
      · exact nil
      · rw [none] at pos
        exact absurd pos (by simp)
    have code' := env2.code .readInputs
    x_run code'
    rw [ite_eq_left nil]
    refine (inputHeader (gone := []) site owns s le_rfl more env2 grant' .refl
      (fun i lt => absurd lt (by omega)) (by simp) .refl newPtr spill' regs' w14).bind
      (inputTest more (by omega))
  · have : xs.length ≠ 0 := fun none => ne (by rw [none]; simp)
    have source := s.block.owned
    have target := (RowBlock.granted (fun x own => user_low own) s.since grant' (by omega)).owned
    have apart := new.apart s.block.taken
    refine (inputShift (n := xs.length) (cap := goal) (b := d) (c := q 0) (start := m2) (u0 := w)
      (xs.length - 1) (i := 0) (by omega) env2 source target more.le (by omega) apart .refl
      (by simp) (by simpa using w0) (by simpa using w1) w8
      (fun _ _ => rfl) regs'.df).bind fun t done => ?_
    obtain ⟨pc, u1, g1, m3, seg⟩ := t
    obtain ⟨at_, tls, shift, moved, held, df', env3⟩ := done
    dsimp only at at_ tls shift moved held df' env3
    subst at_ seg
    have ⟨w4, w13, w3, w5, w12, w15, _⟩ := regs'
    have off : Apart (d, 104 * xs.length) (r 4 - 4504#64, 4512) := s.block.apart owns.stack
    have stays := changes_copy (a := r 4 - 104#64) (n := 16) shift (by
      have one := new.apart (s.since.owned owns.stack)
      simpa using ⟨by region, by region⟩)
    have newPtr3 : readLE m3 (r 4 - 104#64) 8 = q 0 := by x_fact
    have spill3 : readLE m3 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal) := by x_fact
    have header := changes_copy (a := h) (n := 24) shift (by
      have one := new.apart (s.since.owned owns.object)
      have two : Apart (d, 104 * xs.length) (h, 24) := s.block.apart owns.object
      simpa using ⟨by region, by region⟩)
    have first3 : readLE m3 h 8 = d := by x_fact
    have stop3 : readLE m3 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * xs.length) := by x_fact
    exact (inputDrop site owns s le_rfl more env3 grant' shift moved first3 stop3 newPtr3 spill3
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
      (by x_fact)).bind (inputTest more (by omega))

end BtcLean.Impl.ISA.X86.Parse
