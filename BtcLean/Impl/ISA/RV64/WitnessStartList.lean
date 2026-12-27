import BtcLean.Impl.ISA.RV64.LoopRedeemCode
import BtcLean.Impl.ISA.RV64.WitnessStartCode
import BtcLean.Impl.ISA.RV64.WitnessStartLayout

/-!
  # verifyWitnessProgram adds a script to the list on RV64

  The function has three copies of the code that appends a script to the list of
  the engine: for the key hash script, for a witness script and for a tapscript. All
  ask growslice for a longer list if the list is full. Then they store the new
  entry and pass the witness to setStack.

  Checked claims:
  * All copies have the same blocks, apart from their offsets.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions}

/-- The memory after the stores of a new entry with the number `k`. -/
def listed (m : Memory) (vm row : Word) (k : Nat) (ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 136) (word (k + 1))) (row + 8) len)
    (row + 16) cap) row ptr

/-- The blocks of one copy. -/
structure ListCode (p : Permissions) (q : ListSite) : Prop where
  /-- A full list goes to growslice. -/
  grows : ∀ {r : Nat → Word} {m : Memory} {f vm table : Word} {k : Nat},
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f →
      (q.asks = true → r 10 = 0) → k < 2 ^ 31 →
    Span p.readable f 432 → f.toNat % 8 = 0 → readLE m (f + 392) 8 = vm →
    Span p.readable vm 440 → vm.toNat % 8 = 0 →
    NewEngine.SliceAt m (vm + 128) table (word k) (word k) →
    CheckedArrives p ⟨verify + word q.parsed, r, m⟩ fun t =>
      t.pc = btcdRV64GrowSliceTrampolineBase ∧ t.regs 1 = verify + word q.back ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = table ∧ t.regs 11 = word (k + 1) ∧ t.regs 12 = word k ∧
        t.regs 13 = 1 ∧ t.regs 14 = btcdRV64ByteSliceTypeBase ∧ t.mem = m
  /-- A list with room stays. -/
  fits : ∀ {r : Nat → Word} {m : Memory} {f vm table : Word} {k c : Nat},
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f →
      (q.asks = true → r 10 = 0) → k < c → c < 2 ^ 31 →
    Span p.readable f 432 → f.toNat % 8 = 0 → readLE m (f + 392) 8 = vm →
    Span p.readable vm 440 → vm.toNat % 8 = 0 →
    NewEngine.SliceAt m (vm + 128) table (word k) (word c) →
    CheckedArrives p ⟨verify + word q.parsed, r, m⟩ fun t =>
      t.pc = verify + word q.room ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 10 = table ∧ t.regs 11 = word (k + 1) ∧ t.mem = m
  /-- The function stores the longer list. -/
  renews : ∀ {r : Nat → Word} {m : Memory} {f vm arr more : Word},
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f → r 10 = arr → r 12 = more →
    Span p.readable f 432 → f.toNat % 8 = 0 → readLE m (f + 392) 8 = vm →
    Span p.writable vm 440 → vm.toNat % 8 = 0 → DataAccess p.readable btcdRV64Barrier 4 →
    readLE m btcdRV64Barrier 4 = 0 → DisjointRead (vm + 144) 8 btcdRV64Barrier 4 →
    CheckedArrives p ⟨verify + word q.back, r, m⟩ fun t =>
      t.pc = verify + word q.room ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 10 = arr ∧ t.regs 11 = r 11 ∧
        t.mem = storeLE 8 (storeLE 8 m (vm + 144) more) (vm + 128) arr
  /-- It stores the entry and passes the witness to setStack. -/
  puts : ∀ {r : Nat → Word} {m : Memory} {f vm arr ptr len cap wit : Word} {k n room : Nat},
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f → r 5 = vm → r 10 = arr →
    r 11 = word (k + 1) → k < 2 ^ 31 → Span p.readable f 432 → f.toNat % 8 = 0 →
    readLE m (f + word q.ptr) 8 = ptr → readLE m (f + word q.len) 8 = len →
    readLE m (f + word q.cap) 8 = cap → readLE m (f + 400) 8 = wit →
    readLE m (f + word q.num) 8 = word (n + q.less) → readLE m (f + 416) 8 = word room →
    Span p.writable vm 440 → vm.toNat % 8 = 0 → Span p.writable (StackPush.slot arr k) 24 →
    (StackPush.slot arr k).toNat % 8 = 0 → DataAccess p.readable btcdRV64Barrier 4 →
    readLE m btcdRV64Barrier 4 = 0 → DisjointRead (vm + 136) 8 btcdRV64Barrier 4 →
    DisjointRead (StackPush.slot arr k) 24 btcdRV64Barrier 4 → DisjointRead (vm + 136) 8 f 432 →
    DisjointRead (StackPush.slot arr k) 24 f 432 →
    CheckedArrives p ⟨verify + word q.room, r, m⟩ fun t =>
      t.pc = btcdRV64SetStackBase ∧ t.regs 1 = verify + word q.done ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = wit ∧ t.regs 12 = word n ∧
        t.mem = listed m vm (StackPush.slot arr k) k ptr len cap

set_option hygiene false in
/-- Read the header of the list. -/
macro "list_header " off:num len:num : tactic => `(tactic| (
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot engine lined fits (by decide) even
  obtain ⟨h1, h2, h3⟩ := header
  rw [show vm + 128 + 0 = vm + 128 from BitVec.add_zero _] at h1
  rw [show vm + 128 + 8 = vm + 136 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show vm + 128 + 16 = vm + 144 by rw [BitVec.add_assoc]; rfl] at h3
  have more : word k + 1 = word (k + 1) := (BitVec.ofNat_add _ _).symm
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase $off $len
  try
    rw [nil rfl, ite_eq_right (by decide)]
    rv_block mapped
  simp only [stack, saved, h1, h2, h3, more]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide),
    slot _ (by decide) (by decide), ?_⟩))

set_option hygiene false in
/-- Decode the call of growslice. -/
macro "list_grows " off:num len:num : tactic => `(tactic| (
  intro r m f vm table k image stack nil small read align saved engine lined header
  list_header $off $len
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the way without growslice. -/
macro "list_fits " off:num len:num : tactic => `(tactic| (
  intro r m f vm table k c image stack nil lt small read align saved engine lined header
  list_header $off $len
  rw [ite_eq_left (decide_eq_true (by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega))]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the stores of a longer list. -/
macro "list_renews " off:num len:num : tactic => `(tactic| (
  intro r m f vm arr more image stack new size read align saved write lined flag off away
  have quiet : readLE (storeLE 8 m (vm + 144) more) btcdRV64Barrier 4 = 0 :=
    (away.read_store _ _).trans off
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase $off $len
  simp only [stack, saved, size, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  row_store write lined
  refine ⟨by subst eq; exact flag, ?_⟩
  rw [ite_eq_left (by rw [beq_iff_eq]; subst eq; exact quiet)]
  rv_block mapped
  simp only [new, store64]
  refine ⟨Spend.rvSlot write lined (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, new, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the stores of the new entry and the call of setStack. -/
macro "list_puts " off:num len:num a:num b:num c:num d:num last:term:max : tactic => `(tactic| (
  intro r m f vm arr ptr len cap wit k n room image stack self base size small read align one two
    three first count last write lined row even flag off away1 away2 apart1 apart2
  replace one : readLE m (f + $a) 8 = ptr := one
  replace two : readLE m (f + $b) 8 = len := two
  replace three : readLE m (f + $c) 8 = cap := three
  replace count : readLE m (f + $d) 8 = _ := count
  have place : 24 * word (k + 1) + (-24 + arr) = StackPush.slot arr k := by
    have := Timelock.seat arr k 0
    rwa [show arr + 0 = arr from BitVec.add_zero _,
      show StackPush.slot arr k + 0 = _ from BitVec.add_zero _] at this
  have shift := Timelock.seat arr k
  have slot (o : Word) (fits : o.toNat + 8 ≤ 432) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (f + o) 8 := Spend.rvSlot read align fits (by decide) even
  have k1 (o : Word) (fits : o.toNat + 8 ≤ 432) (q : Memory) (v : Word) :
      readLE (storeLE 8 q (vm + 136) v) (f + o) 8 = readLE q (f + o) 8 := by
    have := (apart1.field o.toNat 8 fits).read_store q v
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have k2 (d o : Word) (inner : d.toNat + 8 ≤ 24) (fits : o.toNat + 8 ≤ 432) (q : Memory)
      (v : Word) : readLE (storeLE 8 q (StackPush.slot arr k + d) v) (f + o) 8 =
        readLE q (f + o) 8 := apart2.skip inner fits
  have k3 (o : Word) (fits : o.toNat + 8 ≤ 432) (q : Memory) (v : Word) :
      readLE (storeLE 8 q (StackPush.slot arr k) v) (f + o) 8 = readLE q (f + o) 8 := by
    have := k2 0 o (by decide) fits q v
    rwa [show StackPush.slot arr k + 0 = _ from BitVec.add_zero _] at this
  have quiet : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 136) (word (k + 1)))
      (StackPush.slot arr k + 8) len) (StackPush.slot arr k + 16) cap) btcdRV64Barrier 4 = 0 :=
    ((away2.storeField 16 8 (by decide)).read_store _ _).trans
      (((away2.storeField 8 8 (by decide)).read_store _ _).trans ((away1.read_store _ _).trans off))
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase $off $len
  simp only [self, size, store64]
  row_store write lined
  rw [stack, size, base]
  try simp only [BitVec.mul_comm (word (k + 1)) 24]
  rw [shift, k1 _ (by decide), two]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  simp only [store64]
  row_store row even
  rw [stack, shift, k2 8 $c (by decide) (by decide), k1 _ (by decide), three]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  simp only [store64]
  row_store row even
  refine ⟨by subst eq; exact flag, ?_⟩
  rw [ite_eq_right (by
    rw [bne_iff_ne, not_not]
    subst eq
    exact quiet)]
  rv_block mapped
  rw [stack, k2 16 $a (by decide) (by decide), k2 8 $a (by decide) (by decide), k1 _ (by decide),
    one]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [place]
  simp only [store64]
  refine putCode mapped ex (slot_first 8 row even (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [stack, k3 400 (by decide), k3 $d (by decide), k3 416 (by decide),
    k2 16 400 (by decide) (by decide), k2 8 400 (by decide) (by decide), k1 400 (by decide), first,
    k2 16 $d (by decide) (by decide), k2 8 $d (by decide) (by decide), k1 $d (by decide), count]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide),
    slot _ (by decide) (by decide), ?_⟩
  subst eq
  refine ⟨_, .refl, rfl, rfl, stack, rfl, congrArg (· + _) self, rfl, $last, rfl⟩))

/-- One item less. -/
theorem lessened (n : Nat) : word (n + 1) + -1 = word n := by
  rw [word, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The copy for the key hash script. -/
theorem keyList (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size) :
    ListCode p keySite := by
  refine ⟨?grows, ?fits, ?renews, ?puts⟩
  case grows => list_grows 128 40
  case fits => list_fits 128 78
  case renews => list_renews 168 38
  case puts => list_puts 206 80 240 184 192 408 rfl

/-- The copy for a witness script. -/
theorem hashList (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size) :
    ListCode p hashSite := by
  refine ⟨?grows, ?fits, ?renews, ?puts⟩
  case grows => list_grows 688 40
  case fits => list_fits 688 78
  case renews => list_renews 728 38
  case puts => list_puts 766 84 232 160 176 408 (lessened n)

/-- The copy for a tapscript. -/
theorem tapList (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size) (n : Nat) :
    ListCode p (tapSite n) := by
  refine ⟨?grows, ?fits, ?renews, ?puts⟩
  case grows => list_grows 2728 36
  case fits => list_fits 2728 74
  case renews => list_renews 2764 38
  case puts => list_puts 2802 82 224 152 168 200 rfl

end BtcLean.Impl.ISA.RV64.WitnessStart
