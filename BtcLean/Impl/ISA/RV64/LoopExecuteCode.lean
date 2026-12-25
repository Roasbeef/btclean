import BtcLean.Impl.ISA.RV64.LoopElse
import BtcLean.Impl.ISA.RV64.LoopSwitch

/-!
  # The code of btcd's executeOpcode on RV64

  executeOpcode rejects the disabled opcodes, counts the others, checks the size
  of a push, and calls the dispatcher unless the branch does not run.

  Checked claims:
  * The comparisons with constants reach the right block for all 256 opcodes.
  * Each block between them does what this module says, for every opcode and
    every state of the engine.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (Opcode)

set_option maxRecDepth 100000

namespace Checks

/-- The comparisons, constants and jumps of executeOpcode. -/
def code : Program := isa_program btcdRV64ExecuteOpcode 52 704

/-- The listed instructions are in the linked image. -/
theorem code_valid : code.Valid btcdRV64ExecuteOpcode := Program.check_valid (by decide +kernel)

/-- The first test: the block of the disabled opcodes, the one of OP_VERIF and
OP_VERNOTIF, or the count. -/
def first (op : UInt8) : Nat :=
  if (Opcode.ofByte op).isDisabled then 188 else if op = 101 ∨ op = 102 then 270 else 334

/-- The last test, in a branch that does not run: the conditional opcodes
continue, and all others return nil. -/
def last (op : UInt8) : Nat := if (Opcode.ofByte op).isConditional ∧ op ≠ 101 ∧ op ≠ 102 then 600
  else 704

/-- The registers that a walk may change. -/
def scratch (known : Known) : Bool :=
  known.all fun e => (5 ≤ e.1 && e.1 ≤ 9)

/-- The two walks. -/
def walks (op : UInt8) : Prop :=
  (walk code 60 52 [(5, wide op)]).1 = first op ∧
    scratch (walk code 60 52 [(5, wide op)]).2 = true ∧
    (walk code 60 52 [(5, wide op)]).2.lookup 5 = some (wide op) ∧
    (walk code 60 560 [(5, wide op)]).1 = last op ∧
    (last op = 600 → scratch (walk code 60 560 [(5, wide op)]).2 = true) ∧
    (last op = 704 → (walk code 60 560 [(5, wide op)]).2.lookup 10 = some 0 ∧
      (walk code 60 560 [(5, wide op)]).2.lookup 2 = none ∧
      (walk code 60 560 [(5, wide op)]).2.lookup 27 = none)

instance instDecidableWalks (op : UInt8) : Decidable (walks op) := by unfold walks; infer_instance

/-- Both walks reach the listed blocks for every opcode byte. -/
theorem walks_every (op : UInt8) : walks op := by
  have all : ∀ i : Fin 256, walks (UInt8.ofNat i) := by decide +kernel
  have := all ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

set_option hygiene false in
/-- Decode a stretch of executeOpcode. The numbers are its start and its
length. -/
macro "check_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64ExecuteOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len))

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm ra conds : Word} {op : UInt8}
  {n : Nat} {outer : List Bool}

/-- The registers of the caller that the checks keep. -/
def Same (r t : Nat → Word) : Prop := t 2 = r 2 ∧ t 27 = r 27 ∧ ∀ k, 9 < k → k < 15 → t k = r k

/-- A length as a signed number. -/
theorem signed (bound : n < 2 ^ 63) : (word n).toInt = n := by
  rw [word, BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]

/-- The opcode byte as a word. -/
theorem wide_nat : (wide op).toNat = op.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

/-- The test of the innermost conditional. -/
theorem is_one (x : Word) : ((x + -1 == 0) = true) = (x = 1) := by
  rw [beq_iff_eq]
  exact propext ⟨fun h => by bv_decide, fun h => by rw [h]; rfl⟩

/-- executeOpcode opens its frame. -/
theorem opened (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (stack : r 2 = sp + 72) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 72).toNat)
    (write : Span p.writable sp 120) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 48 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        (∀ k, 9 < k → k < 15 → t.regs k = r k) ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (96, 8, r 12)] := by
  rw [show btcdRV64ExecuteOpcodeBase = btcdRV64ExecuteOpcodeBase + BitVec.ofNat 64 0 from rfl]
  check_piece 0 48
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  refine ⟨_, .refl, rfl, BitVec.add_zero _, rfl, fun k low high => ?_, rfl⟩
  simp [put_apply, show k ≠ 2 by omega, show k ≠ 6 by omega]

/-- It reads the opcode byte. -/
theorem reads (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : p.readable (r 11)) (byte : readLE m (r 11) 1 = wide op) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 48, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 52 ∧ t.regs = put r 5 (wide op) ∧ t.mem = m := by
  check_piece 48 4
  rw [byte]
  subst eq
  exact ⟨byte_access read, _, .refl, rfl, rfl, rfl⟩

/-- An opcode that does not count. -/
theorem uncounted (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (five : r 5 = wide op) (free : readLE m (vm + 424) 8 ≠ 0 ∨ op.toNat ≤ 96) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 334, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 422 ∧ Same r t.regs ∧ t.mem = m := by
  check_piece 334 88
  have access : DataAccess p.readable (vm + 424) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  rw [self]
  refine ⟨access, ?_⟩
  by_cases tap : readLE m (vm + 424) 8 = 0
  · rw [tap, ite_eq_right (by decide)]
    rv_block mapped 88
    simp only [five]
    rw [ite_eq_left (by
      rw [decide_eq_true_eq, wide_nat]
      exact free.resolve_left (not_not_intro tap))]
    subst eq
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega]⟩, rfl⟩
  · rw [ite_eq_left (by rwa [bne_iff_ne])]
    subst eq
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega]⟩, rfl⟩

/-- An opcode that counts. -/
theorem counted (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0)
    (five : r 5 = wide op) (tap : readLE m (vm + 424) 8 = 0) (big : 96 < op.toNat)
    (old : readLE m (vm + 376) 8 = word n) (few : n ≤ 201) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 334, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word (if n = 201 then 368 else 430) ∧ Same r t.regs ∧
        t.mem = storeLE 8 m (vm + 376) (word (n + 1)) := by
  check_piece 334 34
  rw [self]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [tap, ite_eq_right (by decide)]
  rv_block mapped 34
  rw [five, ite_eq_right (by
    rw [decide_eq_true_eq, wide_nat]
    exact Nat.not_le.mpr big)]
  rv_block mapped 34
  simp only [self, old]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
    fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped 34
  have one : word n + 1 = word (n + 1) := (BitVec.ofNat_add _ _).symm
  rw [one]
  have side : (decide ((word (n + 1)).toInt ≤ BitVec.toInt (201 : Word)) = true) = ¬ n = 201 := by
    rw [decide_eq_true_eq, signed (by omega)]
    change (((n + 1 : Nat) : Int) ≤ 201) = _
    exact propext (by omega)
  simp only [side]
  subst eq
  by_cases last : n = 201
  · rw [ite_eq_right (not_not_intro last), ite_eq_left last]
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega, show k ≠ 5 by omega]⟩, rfl⟩
  · rw [ite_eq_left last, ite_eq_right last]
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega, show k ≠ 5 by omega]⟩, rfl⟩

/-- A push of more than 520 bytes. -/
theorem long (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (size : r 13 = word n) (many : 520 < n) (bound : n < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 422, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 714 ∧ Same r t.regs ∧ t.mem = m := by
  check_piece 422 8
  rw [size, ite_eq_left (by
    rw [decide_eq_true_eq, signed bound]
    change (520 : Int) < _
    omega)]
  subst eq
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
    simp [put_apply, show k ≠ 5 by omega]⟩, rfl⟩

/-- Any other push. -/
theorem short (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (size : r 13 = word n) (few : n ≤ 520) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 422, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 430 ∧ Same r t.regs ∧ t.mem = m := by
  check_piece 422 8
  rw [size, ite_eq_right (by
    rw [decide_eq_true_eq, signed (by omega)]
    change ¬ (520 : Int) < _
    omega)]
  subst eq
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
    simp [put_apply, show k ≠ 5 by omega]⟩, rfl⟩

/-- The policy flag for constant script codes is off. -/
theorem separates (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (lax : readLE m vm 4 &&& 1048576 = 0)
    (first : p.readable (r 11)) (byte : readLE m (r 11) 1 = wide op) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 430, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 532 ∧ Same r t.regs ∧ t.regs 5 = wide op ∧
        t.mem = m := by
  check_piece 430 102
  rw [byte]
  refine ⟨byte_access first, ?_⟩
  by_cases sep : 171 = wide op
  · rw [ite_eq_right (by rw [bne_iff_ne]; exact not_not_intro sep)]
    rv_block mapped 102
    simp only [self]
    refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
    by_cases tap : readLE m (vm + 424) 8 = 0
    · rw [tap, ite_eq_right (by decide)]
      rv_block mapped 102
      simp only [self]
      refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
      by_cases program : readLE m (vm + 392) 8 = 0
      · rw [program, ite_eq_right (by decide)]
        rv_block mapped 102
        simp only [self]
        rw [lax, ite_eq_left (by decide)]
        subst eq
        exact ⟨slot_first 4 read lined (by decide) (by decide), _, .refl, rfl,
          ⟨rfl, rfl, fun k low high => by
            simp [put_apply, show k ≠ 5 by omega, show k ≠ 6 by omega,
              show k ≠ 31 by omega]⟩, rfl, rfl⟩
      · rw [ite_eq_left (by rwa [bne_iff_ne])]
        subst eq
        exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
          simp [put_apply, show k ≠ 5 by omega, show k ≠ 6 by omega]⟩, rfl, rfl⟩
    · rw [ite_eq_left (by rwa [bne_iff_ne])]
      subst eq
      exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
        simp [put_apply, show k ≠ 5 by omega, show k ≠ 6 by omega]⟩, rfl, rfl⟩
  · rw [ite_eq_left (by rwa [bne_iff_ne])]
    subst eq
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 5 by omega, show k ≠ 6 by omega]⟩, rfl, rfl⟩

/-- In a branch that runs every opcode continues. -/
theorem runs (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (which : readLE m (vm + 360) 8 = 0 ∨ outer.length + 1 < 2 ^ 60 ∧
      readLE m (vm + 360) 8 = word (outer.length + 1) ∧
      readLE m (vm + 352) 8 = conds ∧ DataAccess p.readable (lastCond conds outer) 8 ∧
      readLE m (lastCond conds outer) 8 = 1) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 532, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 600 ∧ Same r t.regs ∧ t.mem = m := by
  check_piece 532 68
  rw [self]
  have access (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  refine ⟨access _ (by decide) (by decide), access _ (by decide) (by decide), ?_⟩
  rcases which with none | ⟨small, len, at_, last, on⟩
  · rw [none, ite_eq_left (by decide)]
    subst eq
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega, show k ≠ 7 by omega]⟩, rfl⟩
  · rw [len, at_, ite_eq_right (some_open _ small)]
    rv_block mapped 68
    rw [last_slot, ite_eq_left (by rw [is_one, on])]
    subst eq
    exact ⟨last, _, .refl, rfl, ⟨rfl, rfl, fun k low high => by
      simp [put_apply, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega]⟩, rfl⟩

/-- In any other branch the opcode decides. -/
theorem idles (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (small : outer.length + 1 < 2 ^ 60) (len : readLE m (vm + 360) 8 = word (outer.length + 1))
    (at_ : readLE m (vm + 352) 8 = conds) (access : DataAccess p.readable (lastCond conds outer) 8)
    (other : readLE m (lastCond conds outer) 8 ≠ 1) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 532, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word 560 ∧ Same r t.regs ∧ t.regs 5 = r 5 ∧
        t.mem = m := by
  check_piece 532 28
  rw [self]
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [len, at_, ite_eq_right (some_open _ small)]
  rv_block mapped 28
  rw [last_slot, ite_eq_right (by rwa [is_one])]
  subst eq
  exact ⟨access, _, .refl, rfl, ⟨rfl, rfl, fun k low high => by
    simp [put_apply, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega]⟩, rfl, rfl⟩

/-- The call of the dispatcher. The policy rule on minimal pushes is off. -/
theorem calls (image : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (run : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lax : readLE m (vm + 312) 1 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word 600, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + word 690 ∧
        Same r t.regs ∧ t.mem = m := by
  check_piece 600 90
  rw [self]
  refine ⟨byte_access (read.2 312 (by decide)), ?_⟩
  rw [lax, ite_eq_left (by decide)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, fun k low high => by
    simp [put_apply, show k ≠ 8 by omega, show k ≠ 1 by omega]⟩, rfl⟩

/-- executeOpcode closes its frame and returns. -/
def Closes (off : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (sp ra : Word),
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size → r 2 = sp →
    DataAccess p.readable sp 8 → readLE m sp 8 = ra →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = m

/-- After the dispatcher. -/
theorem closes_run : Closes 690 := by
  intro p r m sp ra image run stack read link
  check_piece 690 10
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- After a skipped opcode. -/
theorem closes_skip : Closes 704 := by
  intro p r m sp ra image run stack read link
  check_piece 704 10
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- After the conversion of an error executeOpcode returns its interface. -/
def Ends (off : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (sp ra : Word),
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size → r 2 = sp →
    DataAccess p.readable sp 8 → readLE m sp 8 = ra →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m

/-- From offset `off` the block stores the error value and calls the conversion,
which returns to offset `next`. -/
def Fills (off next : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f : Word),
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size → r 2 = f →
    Span p.writable f 120 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧
        t.regs 1 = btcdRV64ExecuteOpcodeBase + word next ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = f + word 48 ∧
        ∃ a b c, t.mem = puts m f [(48, 8, a), (56, 8, b), (64, 8, c)]

/-- From offset `off` the block passes a constant string and the name of the
opcode to the concatenation, which returns to offset `next`. -/
def AsksTwo (off next : Nat) (text len : Word) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (entry : Word),
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size → r 11 = entry →
    DataAccess p.readable (entry + 8) 8 → DataAccess p.readable (entry + 16) 8 →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConcatString2TrampolineBase ∧
        t.regs 1 = btcdRV64ExecuteOpcodeBase + word next ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = text ∧ t.regs 12 = len ∧
        t.regs 13 = readLE m (entry + 8) 8 ∧
        t.regs 14 = readLE m (entry + 16) 8 ∧ t.mem = m

/-- Decode the return of an error. -/
macro "check_end " start:num len:num : tactic => `(tactic| (
  intro p r m sp ra image run stack read link
  refine region_enter (isa_region btcdRV64ExecuteOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [stack, link]
  subst eq
  exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩))

/-- Decode the stores of an error block. -/
macro "check_fill " start:num len:num : tactic => `(tactic| (
  intro p r m f image run stack write align
  refine region_enter (isa_region btcdRV64ExecuteOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩))

/-- Decode a block that loads the name of the opcode and joins two strings. -/
macro "check_two " start:num len:num : tactic => `(tactic| (
  intro p r m entry image run at_ name size
  refine region_enter (isa_region btcdRV64ExecuteOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  simp only [at_]
  subst eq
  exact ⟨name, size, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- The message for a disabled opcode. -/
theorem disabled_asks : AsksTwo 188 210 0x5a5840 35 := by check_two 188 22

/-- Its error value. -/
theorem disabled_fills : Fills 210 232 := by check_fill 210 22

/-- Its return. -/
theorem disabled_ends : Ends 232 := by check_end 232 20

/-- The message for OP_VERIF and OP_VERNOTIF. -/
theorem reserved_asks : AsksTwo 270 292 0x5a5863 35 := by check_two 270 22

/-- Its error value. -/
theorem reserved_fills : Fills 292 314 := by check_fill 292 22

/-- Its return. -/
theorem reserved_ends : Ends 314 := by check_end 314 20

/-- The error value for one opcode too many. -/
theorem many_fills : Fills 368 402 := by check_fill 368 34

/-- Its return. -/
theorem many_ends : Ends 402 := by check_end 402 20

/-- The error value for a long push. -/
theorem long_fills : Fills 714 748 := by check_fill 714 34

/-- Its return. -/
theorem long_ends : Ends 748 := by check_end 748 20

end Checks

end BtcLean.Impl.ISA.RV64.Loop
