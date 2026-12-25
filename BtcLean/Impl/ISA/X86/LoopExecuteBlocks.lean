import BtcLean.Impl.ISA.LoopCounted
import BtcLean.Impl.ISA.X86.LoopDispatch
/-!
  # The checks of btcd's x86-64 executeOpcode

  After the test for disabled opcodes the method refuses OP_VERIF and
  OP_VERNOTIF. It counts the opcode or tests the length of the pushed bytes. If
  the current branch does not run, it only goes on for the four conditional
  opcodes.

  Checked claims:
  * For every opcode the method ends its checks at an error or with the counted
    opcode, as the Script rule says.
  * It reaches the call of the dispatcher if and only if the branch runs or the
    opcode is conditional.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

private theorem high_byte (b : BitVec 8) :
    (b.zeroExtend 64 <<< 56).toNat = b.toNat * 2 ^ 56 := by
  have := b.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

/-- The test of an opcode byte for equality. -/
theorem byte_eq (op : UInt8) (c : BitVec 8) :
    (wide op <<< 56 == c.zeroExtend 64 <<< 56) = decide (op.toNat = c.toNat) := by
  rw [wide, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, high_byte,
    high_byte]
  change op.toNat * _ = _ ↔ _
  omega

/-- The unsigned comparison of an opcode byte. -/
theorem byte_lt (op : UInt8) (c : BitVec 8) :
    decide ((wide op <<< 56).toNat < (c.zeroExtend 64 <<< 56).toNat) =
      decide (op.toNat < c.toNat) := by
  rw [wide, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, high_byte, high_byte]
  change op.toNat * _ < _ ↔ _
  omega

variable {j : Job} {v : Visit} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- How the checks end: with one of the errors, or behind them with the counted
opcode. -/
def Checks (j : Job) (v : Visit) (m : Memory) (r : Nat → Word) (t : State) : Prop :=
  (∀ k, k ≠ 2 → t.regs k = r k) ∧
    ((t.pc = btcdAMD64ExecuteOpcodeBase + word 140 ∧ t.mem = m ∧
        (v.op.toNat = 101 ∨ v.op.toNat = 102)) ∨
      (t.pc = btcdAMD64ExecuteOpcodeBase + word 265 ∧ t.mem = countStore j v m ∧
        201 < countWith j.ctx v.op v.st.opCount) ∨
      (t.pc = btcdAMD64ExecuteOpcodeBase + word 641 ∧ t.mem = m ∧ 520 < v.data.bytes.length) ∨
      (t.pc = btcdAMD64ExecuteOpcodeBase + word 341 ∧ t.mem = countStore j v m ∧
        ¬(v.op.toNat = 101 ∨ v.op.toNat = 102) ∧ countWith j.ctx v.op v.st.opCount ≤ 201 ∧
        v.data.bytes.length ≤ 520))

/-- The engine has no script path exactly for the rules before BIP342. -/
theorem mode_pre {pl : Place} {op : UInt8} {version : BtcLean.Script.SigVersion}
    (h : Mode m pl op version) : pl.tap = 0 ↔ version.isPreTapscript = true := by
  cases version
  · exact ⟨fun _ => rfl, fun _ => h.1⟩
  · exact ⟨fun _ => rfl, fun _ => h.1⟩
  · exact ⟨fun zero => absurd zero h.1, fun no => absurd no (by decide)⟩

/-- The method refuses OP_VERIF and OP_VERNOTIF, it counts the opcode, and it
refuses one opcode too many and a push that is too long. -/
theorem execute_checks (h : Fetched j v m) (user : Canonical j.p)
    (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan j.p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (byte : r 2 = wide v.op) (r0 : r 0 = j.pl.vm) (r7 : r 7 = word v.data.bytes.length) :
    CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 129, r, f, m, fs⟩ (Checks j v m r) := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (h.holds.engine.read.field off n le)
  have tap := h.holds.engine.tap
  obtain ⟨count, few⟩ := h.holds.count
  x86_block code 219
  x86_norm [byte]
  rw [byte_eq]
  by_cases one : v.op.toNat = 101
  · rw [ite_eq_left (by simpa using one)]
    exact ⟨by dsimp only; decide, _, .refl, fun _ _ => rfl, .inl ⟨rfl, rfl, .inl one⟩⟩
  rw [ite_eq_right (by simpa using one)]
  x86_block code 219
  x86_norm [byte]
  rw [byte_eq]
  by_cases two : v.op.toNat = 102
  · rw [ite_eq_right (by simpa using two)]
    exact ⟨by dsimp only; decide, _, .refl, fun _ _ => rfl, .inl ⟨rfl, rfl, .inr two⟩⟩
  rw [ite_eq_left (by simpa using two)]
  x86_block code
  x86_norm [byte, r0]
  refine ⟨engine 424 8 (by decide), ?_⟩
  have pre := mode_pre h.mode
  have other : ¬(v.op.toNat = 101 ∨ v.op.toNat = 102) := by simp only [one, two, or_self,
    not_false_eq_true]
  -- The test of the length for an opcode that is not counted.
  have rest (no : ¬Counts j.ctx v.op) (g : Flags) :
      CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 328, r, g, m, fs⟩ (Checks j v m r) := by
    have size := h.size
    have same := (countWith_eq (n := v.st.opCount)).2 no
    x86_block code 341
    x86_norm [r7]
    rw [show (520#64).toInt = 520 from rfl,
      Tokenizer.word_signed (n := v.data.bytes.length) (by omega)]
    by_cases long : 520 < v.data.bytes.length
    · rw [ite_eq_left (by simpa using long)]
      exact ⟨by dsimp only; decide, _, .refl, fun _ _ => rfl,
        .inr (.inr (.inl ⟨rfl, rfl, long⟩))⟩
    rw [ite_eq_right (by simpa using long)]
    exact ⟨by dsimp only; decide, _, .refl, fun _ _ => rfl,
      .inr (.inr (.inr ⟨rfl, (countStore_same no).symm, other, by omega, by omega⟩))⟩
  by_cases tapped : j.pl.tap = 0
  · rw [ite_eq_right (by
      rw [show readLE m (j.pl.vm + 424#64) 8 = j.pl.tap from tap, tapped]; decide)]
    x86_block code
    x86_norm [byte]
    rw [byte_eq, byte_lt]
    by_cases low : v.op.toNat ≤ 96
    · rw [ite_eq_left (by simp; omega)]
      exact rest (fun c => by have := c.2; omega) _
    have yes : Counts j.ctx v.op := ⟨pre.mp tapped, by omega⟩
    have plain : v.data.bytes = [] := h.plain (.inr (by omega))
    rw [ite_eq_right (by simp; omega)]
    x86_block code
    x86_norm [r0]
    refine ⟨engine 376 8 (by decide), ?_⟩
    have next : word v.st.opCount + 1#64 = word (v.st.opCount + 1) := by
      rw [word, word, BitVec.ofNat_add]
    have new := countStore_new (m := m) yes
    have total := (countWith_eq (n := v.st.opCount)).1 yes
    rw [show readLE m (j.pl.vm + 376#64) 8 = word v.st.opCount from count, next]
    refine store_next code ex (user.write (h.holds.engine.write.field 376 8 (by decide)))
      fun code => ?_
    x86_block code 341
    x86_norm [r0]
    rw [Tokenizer.word_signed (n := v.st.opCount + 1) (by omega)]
    have limit : (201#64).toInt = 201 := rfl
    by_cases many : 201 < v.st.opCount + 1
    · rw [ite_eq_right (by simp only [limit, decide_eq_true_eq]; omega)]
      exact ⟨by dsimp only; decide, _, .refl,
        fun k ne => by simp only [put_apply, ne, ↓reduceIte],
        .inr (.inl ⟨rfl, new.symm, by omega⟩)⟩
    rw [ite_eq_left (by simp only [limit, decide_eq_true_eq]; omega)]
    exact ⟨by dsimp only; decide, _, .refl,
      fun k ne => by simp only [put_apply, ne, ↓reduceIte],
      .inr (.inr (.inr ⟨rfl, new.symm, other, by omega, by rw [plain]; decide⟩))⟩
  · rw [ite_eq_left (by
      rw [show readLE m (j.pl.vm + 424#64) 8 = j.pl.tap from tap]; simpa using tapped)]
    exact rest (fun c => tapped (pre.mpr c.1)) _

/-- Where the method goes behind its checks. -/
def Branches (m : Memory) (r : Nat → Word) (conds : List Bool) (op : UInt8) (t : State) : Prop :=
  t.mem = m ∧ (∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 10 → t.regs k = r k) ∧
    t.pc = btcdAMD64ExecuteOpcodeBase + word (
      if conds.all id = true ∨ (BtcLean.Script.Opcode.ofByte op).isConditional = true then 619
      else 630)

variable {st : BtcLean.Script.ExecState} {conds rec : Word} {room : Nat} {op : UInt8}
  {a : StackArea}

/-- The place of the last word of an array. -/
theorem last_slot (n : Nat) : word (n + 1) <<< 3 + 18446744073709551608#64 = word (8 * n) := by
  have scale : word (8 * n) = word n <<< 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, Nat.mul_comm, BitVec.ofNat_mul]
    rfl
  rw [scale, word, word, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = w
  bv_decide

private theorem every {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i)) (op : UInt8) :
    P op := by
  have := h ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- The bytes of the conditional opcodes. -/
theorem conditional_bytes (op : UInt8) (other : ¬(op.toNat = 101 ∨ op.toNat = 102)) :
    (BtcLean.Script.Opcode.ofByte op).isConditional = true ↔
      op.toNat = 99 ∨ op.toNat = 100 ∨ op.toNat = 103 ∨ op.toNat = 104 := by
  revert op
  exact every (by decide +kernel)

private theorem branch_tail (other : ¬(op.toNat = 101 ∨ op.toNat = 102))
    (h : Holds j.p j.H a v.I j.ctx j.pl conds room st m) (user : Canonical j.p)
    (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan j.p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (r0 : r 0 = j.pl.vm) (r2 : r 2 = wide op) :
    CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 443, r, f, m, fs⟩
      (Branches m r st.conditions op) := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (h.engine.read.field off n le)
  obtain ⟨at_, len, _⟩ := h.record
  obtain ⟨-, few, small, stack⟩ := h.conditions
  x86_block code
  x86_norm [r0]
  refine ⟨engine 360 8 (by decide), engine 352 8 (by decide), ?_⟩
  rw [show readLE m (j.pl.vm + 360#64) 8 = _ from len,
    show readLE m (j.pl.vm + 352#64) 8 = _ from at_]
  -- The verification flag for numbers is off, so the method goes on to the call.
  have run (q : Nat → Word) (g : Flags) (zero : q 0 = j.pl.vm)
      (same : ∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 10 → q k = r k)
      (yes : st.conditions.all id = true ∨
        (BtcLean.Script.Opcode.ofByte op).isConditional = true) :
      CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 505, q, g, m, fs⟩
        (Branches m r st.conditions op) := by
    x86_block code 619
    x86_norm [zero]
    refine ⟨engine 312 1 (by decide), ?_⟩
    rw [show readLE m (j.pl.vm + 312#64) 1 = _ from h.engine.lax.1, ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, same, by rw [ite_eq_left yes]⟩
  cases shape : st.conditions with
  | nil =>
    rw [shape] at run
    rw [ite_eq_left (by simp [word])]
    exact run _ _ (by simp [put, r0]) (fun k _ a b _ => by simp [put, a, b]) (.inl rfl)
  | cons c outer =>
    rw [shape] at run few stack
    simp only [List.length_cons] at few ⊢
    rw [ite_eq_right (by
      rw [beq_iff_eq]
      intro eq
      have := congrArg BitVec.toNat eq
      rw [word, BitVec.toNat_ofNat] at this
      change _ = 0 at this
      omega)]
    x86_block code
    x86_norm [r0]
    have own := h.owned (conds, 8 * room) (by simp [cells])
    rw [last_slot, show readLE m (conds + word (8 * outer.length)) 8 = _ from stack.1]
    refine ⟨user.read (own.read.field (8 * outer.length) 8 (by omega)), ?_⟩
    by_cases live : (c :: outer).all id = true
    · rw [ite_eq_left (by
        obtain ⟨rfl, all⟩ : c = true ∧ outer.all id = true := by simpa using live
        rw [condWord, ite_eq_left all]
        rfl)]
      exact run _ _ (by simp [put, r0]) (fun k _ a b d => by simp [put, a, b, d]) (.inl live)
    rw [ite_eq_right (by
      intro one
      rw [beq_iff_eq] at one
      unfold condWord at one
      cases c <;> cases all : outer.all id <;> simp_all)]
    have kind := conditional_bytes op other
    have stop (q : Nat → Word) (g : Flags)
        (same : ∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 10 → q k = r k)
        (no : ¬(op.toNat = 99 ∨ op.toNat = 100 ∨ op.toNat = 103 ∨ op.toNat = 104)) :
        CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 630, q, g, m, fs⟩
          (Branches m r (c :: outer) op) :=
      ⟨by dsimp only; decide, _, .refl, rfl, same, by
        rw [ite_eq_right (not_or.mpr ⟨live, fun yes => no (kind.mp yes)⟩)]; rfl⟩
    have regs : ∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 10 →
        put (put (put r 8 (word (outer.length + 1))) 9 conds) 10 (condWord c outer) k = r k :=
      fun k _ a b d => by simp [put, a, b, d]
    have zero : put (put (put r 8 (word (outer.length + 1))) 9 conds) 10 (condWord c outer) 0 =
      j.pl.vm := by simp [put, r0]
    x86_block code 505 630
    x86_norm [r2]
    rw [byte_eq, byte_lt]
    by_cases high : 100 < op.toNat
    · rw [ite_eq_left (by simp; omega)]
      x86_block code 505 630
      x86_norm [r2]
      rw [byte_eq]
      by_cases els : op.toNat = 103
      · rw [ite_eq_left (by simpa using els)]
        exact run _ _ zero regs (.inr (kind.mpr (by omega)))
      rw [ite_eq_right (by simpa using els)]
      x86_block code 505 630
      x86_norm [r2]
      rw [byte_eq]
      by_cases fin : op.toNat = 104
      · rw [ite_eq_right (by simpa using fin)]
        exact run _ _ zero regs (.inr (kind.mpr (by omega)))
      rw [ite_eq_left (by simpa using fin)]
      exact stop _ _ regs (by omega)
    rw [ite_eq_right (by simp; omega)]
    x86_block code 505 630
    x86_norm [r2]
    rw [byte_eq]
    by_cases if' : op.toNat = 99
    · rw [ite_eq_left (by simpa using if')]
      exact run _ _ zero regs (.inr (kind.mpr (by omega)))
    rw [ite_eq_right (by simpa using if')]
    x86_block code 505 630
    x86_norm [r2]
    rw [byte_eq]
    by_cases notIf : op.toNat = 100
    · rw [ite_eq_left (by simpa using notIf)]
      exact run _ _ zero regs (.inr (kind.mpr (by omega)))
    rw [ite_eq_right (by simpa using notIf)]
    x86_block code 505 630
    x86_norm [r2]
    exact stop _ _ regs (by omega)

private theorem clear_bit (w : Word) (clear : w &&& 1048576 = 0) : w.getLsbD 20 = false := by
  bv_decide

/-- The branch runs, or the opcode is conditional. -/
theorem execute_branch (other : ¬(op.toNat = 101 ∨ op.toNat = 102))
    (h : Holds j.p j.H a v.I j.ctx j.pl conds room st m) (user : Canonical j.p)
    (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan j.p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan j.p.readable rec 1) (byte : readLE m rec 1 = wide op)
    (r0 : r 0 = j.pl.vm) (r3 : r 3 = rec) :
    CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 341, r, f, m, fs⟩
      (Branches m r st.conditions op) := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (h.engine.read.field off n le)
  have tap := h.engine.tap
  have flags := h.engine.flags
  have go (q : Nat → Word) (g : Flags) (zero : q 0 = j.pl.vm) (two : q 2 = wide op)
      (same : ∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 10 → q k = r k) :
      CheckedArrives j.p ⟨btcdAMD64ExecuteOpcodeBase + 443, q, g, m, fs⟩
        (Branches m r st.conditions op) :=
    arrives_mono (branch_tail other h user code ex zero two) fun t ⟨mem, regs, pc⟩ =>
      ⟨mem, fun k a b c d => (regs k a b c d).trans (same k a b c d), pc⟩
  x86_block code 443
  x86_norm [r0, r3, byte]
  refine ⟨read, ?_⟩
  rw [byte_eq]
  by_cases sep : op.toNat = 171
  swap
  · rw [ite_eq_left (by simpa using sep)]
    exact go _ _ (by simp [put, r0]) (by simp [put]) fun k a _ _ _ => by simp [put, a]
  rw [ite_eq_right (by simpa using sep)]
  x86_block code 443
  x86_norm [r0]
  refine ⟨engine 424 8 (by decide), ?_⟩
  rw [show readLE m (j.pl.vm + 424#64) 8 = _ from tap]
  by_cases tapped : j.pl.tap = 0
  swap
  · rw [ite_eq_left (by simpa using tapped)]
    exact go _ _ (by simp [put, r0]) (by simp [put]) fun k a _ _ _ => by simp [put, a]
  rw [ite_eq_right (by rw [tapped]; decide)]
  x86_block code 443
  x86_norm [r0]
  refine ⟨engine 392 8 (by decide), ?_⟩
  by_cases witness : readLE m (j.pl.vm + 392#64) 8 = 0
  swap
  · rw [ite_eq_left (by simpa using witness)]
    exact go _ _ (by simp [put, r0]) (by simp [put]) fun k a _ _ _ => by simp [put, a]
  rw [ite_eq_right (by rw [witness]; decide)]
  x86_block code 443
  x86_norm [r0]
  refine ⟨by simpa using engine 0 4 (by decide), ?_⟩
  have clear := clear_bit _ (Spend.flagWord_separator j.ctx.flags)
  rw [show readLE m j.pl.vm 4 = _ from flags, Spend.flagWord_loaded, clear,
    ite_eq_left (by decide)]
  exact go _ _ (by simp [put, r0]) (by simp [put]) fun k a b _ _ => by simp [put, a, b]

end BtcLean.Impl.ISA.X86.Loop
