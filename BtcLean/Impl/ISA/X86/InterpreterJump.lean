import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterTarget
import BtcLean.Script.Interpreter.Opcode

/-!
  # From a checked token to the handler on x86-64

  After the count of the opcode EvalScript rejects the disabled opcodes. A
  tapscript comes here without a count and with every opcode. In a
  branch that is executed every other opcode goes to its handler. In a
  branch that is not executed only the conditional opcodes do. All others go
  to the end of the loop.

  Checked claims:
  * `jumpTable`: the jump through the table leads to the listed handler.
  * `counting`: a count below the limit is accepted.
  * `jumpLive`, `jumpConditional`, `jumpSkipped`, `jumpSeparator`,
    `jumpDisabled`: these are the only outcomes for an opcode after the count.
  * `jumpUncounted`: an opcode up to OP_16 reaches its handler.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo c : Word} {r : Nat → Word}
  {f : Flags} {op count : Nat} {live : Bool}

/-- The unsigned comparison of `op - k` with `n`, as the code computes it.
The word `d` is minus `k`. -/
private abbrev over (d n : Word) (op : Nat) : Bool :=
  !(decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (word op + d))))).toNat <
        (BitVec.zeroExtend 64 (BitVec.truncate 32 n)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (word op + d)))) == BitVec.zeroExtend 64 (BitVec.truncate 32 n))

private theorem overTable : ∀ op < 256, over 18446744073709551537#64 107#64 op =
    decide (op < 0x4f ∨ 0xba < op) := by
  decide +kernel

private theorem overDisabled : ∀ op < 256, over 18446744073709551490#64 27#64 op =
    decide (op < 0x7e ∨ 0x99 < op) := by
  decide +kernel

private theorem overConditional : ∀ op < 256, over 18446744073709551517#64 5#64 op =
    decide (op < 0x63 ∨ 0x68 < op) := by
  decide +kernel

/-- The index into the table. -/
private theorem index : ∀ op < 256, 0x4f ≤ op → BitVec.zeroExtend 64 (BitVec.truncate 32
    (word op + 18446744073709551537#64)) <<< 2 = BitVec.ofNat 64 (4 * (op - 79)) := by
  decide +kernel

/-- An opcode behind the table has no handler. -/
private theorem behind : ∀ op < 256, 0xba < op → handlerPlace op = 1269 := by decide +kernel

/-- Every handler has a user address. -/
private theorem places : ∀ op < 256,
    (evalEntry + BitVec.ofNat 64 (handlerPlace op)).toNat < 2 ^ 47 := by decide +kernel

/-- Zero is not negative, and neither is an opcode. -/
private theorem positive : ∀ op < 256,
    (!decide ((BitVec.truncate 32 (word op)).toInt < 0)) = true := by
  decide +kernel

/-- The place of the table relative to the code. -/
private theorem tablePlace (x : Word) :
    Piece.loop.base + (616#64 + (7#64 + (4580095#64 + x))) = coreAMD64EvalDispatchBase + x := by
  have : Piece.loop.base + (616#64 + (7#64 + 4580095#64)) = coreAMD64EvalDispatchBase := by decide
  rw [← this]
  simp only [BitVec.add_assoc]

/-- The machine has moved to `pc`. Only the three scratch registers differ. -/
def Moved (r : Nat → Word) (m : Memory) (fs pc : Word) (t : State) : Prop :=
  t.pc = pc ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 14 → t.regs i = r i) ∧ t.mem = m

/-- Two such moves after each other. -/
private theorem Moved.andThen {a b z : Word}
    (h : CheckedArrives p ⟨a, r, f, m, fs⟩ (Moved r m fs b))
    (next : ∀ q g, (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 14 → q i = r i) →
      CheckedArrives p ⟨b, q, g, m, fs⟩ (Moved q m fs z)) :
    CheckedArrives p ⟨a, r, f, m, fs⟩ (Moved r m fs z) := by
  obtain ⟨safe, ⟨pcT, q, g, mT, fsT⟩, before, there⟩ := h
  obtain ⟨pcE, tlsE, kept, same⟩ := there
  dsimp only at pcE tlsE kept same
  subst pcE tlsE same
  obtain ⟨-, u, path, pcU, tlsU, keptU, memU⟩ := next q g kept
  exact ⟨safe, u, before.trans path, pcU, tlsU, fun i h0 h2 h14 =>
    (keptU i h0 h2 h14).trans (kept i h0 h2 h14), memU⟩

/-- The jump through the table. -/
theorem jumpTable (linked : Linked p m)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432) (code : r 6 = word op)
    (byte : op < 256) (named : 0x4f ≤ op) (separator : op ≠ 0xab) :
    CheckedArrives p ⟨evalEntry + 1094, r, f, m, fs⟩
      (Moved r m fs (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1094 = Piece.loop.base + 604 by decide]
  have test := overTable op byte
  by_cases far : 0xba < op
  · x86_steps 1 linked ex linked [code]
    rw [ite_eq_left (test.trans (decide_eq_true (.inr far)))]
    exact ⟨by dsimp only; decide, _, .refl, by rw [behind op byte far]; dsimp only; decide, rfl,
      fun i h0 h2 _ => by simp [put_apply, h0], rfl⟩
  · x86_steps 1 linked ex linked [code]
    rw [ite_eq_right fun yes => by have := of_decide_eq_true (test.symm.trans yes); omega]
    x86_steps 1 linked ex linked [code]
    rw [index op byte named, tablePlace, dispatch_offset table (by decide +kernel)
      (by change _ ≤ 432; omega)]
    have place := target_table (op - 79) (by omega) (by omega)
    rw [show 79 + (op - 79) = op by omega, tableOffset] at place
    refine ⟨read.field (4 * (op - 79)) 4 (by omega), ?_⟩
    rw [show Piece.loop.base + 4580718#64 = coreAMD64EvalDispatchBase by decide, place]
    exact ⟨places op byte, _, .refl, rfl, rfl, fun i h0 h2 _ => by simp [put_apply, h0, h2], rfl⟩

/-- Set exactly for the opcodes in the range that are not disabled. -/
private theorem allowedBit : ∀ op < 256, 0x7e ≤ op → op ≤ 0x99 →
    (18446744073449405968#64).getLsbD ((BitVec.zeroExtend 64 (BitVec.truncate 32
      (word op + 18446744073709551490#64))).toNat % 64) = decide (op ∉ Opcode.disabledBytes) := by
  decide +kernel

/-- No disabled opcode is outside of the range. -/
private theorem allowedOutside : ∀ op < 256, op < 0x7e ∨ 0x99 < op →
    op ∉ Opcode.disabledBytes := by
  decide +kernel

/-- The test of a byte that has just been set. -/
private theorem setByte (x : Word) (b : Bool) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (x &&& ~~~255#64 ||| if b = true then 1#64
      else 0#64)))) == 0#64) = !b := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> bv_decide

/-- The low byte is then the result of the failure. -/
private theorem clearedByte (x : Word) : BitVec.truncate 8 (x &&& ~~~255#64 ||| 0#64) = 0#8 := by
  bv_decide

/-- The count is below the limit. -/
theorem counting (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (counted : readLE m (sp + 100#64) 4 = word count)
    (few : count ≤ 201) :
    CheckedArrives p ⟨evalEntry + 1008, r, f, m, fs⟩ (Moved r m fs (evalEntry + 589)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1008 = Piece.loop.base + 518 by decide]
  have less : (word count == 202#64) = false := by
    have := Counts.same (n := count) (k := 202) (by omega) (by decide)
    rw [show word 202 = 202#64 from rfl] at this
    rw [this]
    simp
    omega
  have low := Counts.low (n := count) (by omega)
  have low202 : BitVec.zeroExtend 64 (BitVec.truncate 32 202#64) = 202#64 := by decide
  x86_steps 1 linked ex room [frame, counted, low, low202, less, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i h0 _ _ => by simp [put_apply, h0], rfl⟩

/-- The disabled opcodes are sorted out. The low byte of R14 is zero for
them. -/
private theorem sorted (linked : Linked p m) (code : r 6 = word op) (byte : op < 256) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (fun t => Moved r m fs
      (if op ∈ Opcode.disabledBytes then evalEntry + 1312
        else if 0x7e ≤ op ∧ op ≤ 0x99 then evalEntry + 625 else evalEntry + 1128) t ∧
      (op ∈ Opcode.disabledBytes → (t.regs 14).truncate 8 = 0#8)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 589 = Piece.loop.base + 99 by decide]
  have test := overDisabled op byte
  by_cases mid : 0x7e ≤ op ∧ op ≤ 0x99
  · x86_steps 1 linked ex linked [code]
    rw [ite_eq_right fun yes => by have := of_decide_eq_true (test.symm.trans yes); omega]
    x86_steps 1 linked ex linked [code]
    rw [setByte, allowedBit op byte mid.1 mid.2]
    by_cases off : op ∈ Opcode.disabledBytes
    · simp only [off, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
        fun i h0 h2 h14 => by simp [put_apply, h0, h2, h14], rfl⟩, fun _ => clearedByte _⟩
    · simp only [off, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, mid,
        and_self, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
        fun i h0 h2 h14 => by simp [put_apply, h0, h2, h14], rfl⟩, fun no => no.elim⟩
  · x86_steps 1 linked ex linked [code]
    rw [ite_eq_left (test.trans (decide_eq_true (by omega)))]
    have on := allowedOutside op byte (by omega)
    simp only [on, mid, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      fun i h0 _ _ => by simp [put_apply, h0], rfl⟩, fun no => no.elim⟩

/-- The same without the statement about R14. -/
private theorem classed (linked : Linked p m) (code : r 6 = word op) (byte : op < 256) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (Moved r m fs
      (if op ∈ Opcode.disabledBytes then evalEntry + 1312
        else if 0x7e ≤ op ∧ op ≤ 0x99 then evalEntry + 625 else evalEntry + 1128)) := by
  obtain ⟨safe, t, path, moved, -⟩ := sorted (f := f) (fs := fs) linked code byte
  exact ⟨safe, t, path, moved⟩

/-- An opcode between the disabled ones. -/
private theorem between (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (enabled : readLE m (sp + 112#64) 4 = c)
    (test : noneClosed c = live) :
    CheckedArrives p ⟨evalEntry + 625, r, f, m, fs⟩ (Moved r m fs
      (if live then evalEntry + 1094 else evalEntry + 638)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 625 = Piece.loop.base + 135 by decide]
  x86_steps 1 linked ex room [frame, enabled]
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 c) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = live from test]
  cases live <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ _ _ => rfl, rfl⟩

/-- OP_CODESEPARATOR has its own test. -/
private theorem separatorTest : ∀ op < 256, (!BitVec.zeroExtend 64 (BitVec.truncate 32 (word op)) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 171#64)) = decide (op ≠ 0xab) := by
  decide +kernel

/-- An opcode of a high range or before the disabled ones. -/
private theorem outside (linked : Linked p m) (code : r 6 = word op) (byte : op < 256) :
    CheckedArrives p ⟨evalEntry + 1128, r, f, m, fs⟩ (Moved r m fs
      (if op = 0xab then evalEntry + 1136 else evalEntry + 1069)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1128 = Piece.loop.base + 638 by decide]
  x86_steps 1 linked ex linked [code]
  rw [separatorTest op byte]
  by_cases separator : op = 0xab <;>
    simp only [separator, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ _ _ => rfl, rfl⟩

/-- The current branch runs. -/
private theorem running (linked : Linked p m) (code : r 6 = word op) (byte : op < 256)
    (named : 0x4f ≤ op) :
    CheckedArrives p ⟨evalEntry + 1261, r, f, m, fs⟩ (Moved r m fs (evalEntry + 1094)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1261 = Piece.loop.base + 771 by decide]
  x86_steps 1 linked ex linked [code]
  rw [ite_eq_left (positive op byte)]
  x86_steps 1 linked ex linked [code, signedOver (n := op) (k := 78) (by omega) (by decide),
    show 78 < op by omega, decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ _ _ => rfl, rfl⟩

/-- The branch decides for all other opcodes. -/
private theorem branch (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (byte : op < 256)
    (enabled : readLE m (sp + 112#64) 4 = c) (test : noneClosed c = live) :
    CheckedArrives p ⟨evalEntry + 1069, r, f, m, fs⟩ (Moved r m fs
      (if live then evalEntry + 1261
        else if 0x63 ≤ op ∧ op ≤ 0x68 then evalEntry + 1094 else evalEntry + 638)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1069 = Piece.loop.base + 579 by decide]
  x86_steps 1 linked ex room [frame, enabled]
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 c) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = live from test]
  cases live
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    x86_steps 1 linked ex room [code]
    have test := overConditional op byte
    by_cases cond : 0x63 ≤ op ∧ op ≤ 0x68
    · rw [ite_eq_right fun yes => by have := of_decide_eq_true (test.symm.trans yes); omega,
        ite_eq_left cond]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
        fun i h0 _ _ => by simp [put_apply, h0], rfl⟩
    · rw [ite_eq_left (test.trans (decide_eq_true (by omega))), ite_eq_right cond]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
        fun i h0 _ _ => by simp [put_apply, h0], rfl⟩
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ _ _ => rfl, rfl⟩

/-- A push of the current branch reaches its handler. No minimal encoding is
required. -/
private theorem pushing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (push : op ≤ 0x4e)
    (minimal : readLE m (sp + 68#64) 4 = 0) :
    CheckedArrives p ⟨evalEntry + 1261, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1754 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 7 → t.regs i = r i) ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1261 = Piece.loop.base + 771 by decide]
  x86_steps 1 linked ex room [code]
  rw [ite_eq_left (positive op (by omega))]
  x86_steps 2 linked ex room [frame, code, minimal,
    signedOver (n := op) (k := 78) (by omega) (by decide), show ¬78 < op by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i h7 => by simp [put_apply, h7], rfl⟩

/-- An opcode that is not counted goes to its handler if the current branch
runs. -/
theorem jumpUncounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (small : op ≤ 0x60)
    (minimal : readLE m (sp + 68#64) 4 = 0) :
    CheckedArrives p ⟨evalEntry + 1261, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + BitVec.ofNat 64 (handlerPlace op) ∧ t.fsBase = fs ∧
      (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 7 → i ≠ 14 → t.regs i = r i) ∧ t.mem = m) := by
  by_cases push : op ≤ 0x4e
  · obtain ⟨safe, t, path, pc, tls, kept, same⟩ := pushing (f := f) (fs := fs) linked room frame
      code push minimal
    exact ⟨safe, t, path, by rw [pc, handlerPlace_push push]; rfl, tls,
      fun i _ _ h7 _ => kept i h7, same⟩
  · obtain ⟨safe, t, path, pc, tls, kept, same⟩ := Moved.andThen
      (running (f := f) (fs := fs) linked code (by omega) (by omega)) fun q g kept =>
        jumpTable linked table read ((kept 6 (by decide) (by decide) (by decide)).trans code)
          (by omega) (by omega) (by omega)
    exact ⟨safe, t, path, pc, tls, fun i h0 h2 _ h14 => kept i h0 h2 h14, same⟩

/-- An opcode of the current branch that is not disabled goes to its
handler. -/
theorem jumpLive (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (byte : op < 256)
    (minimal : readLE m (sp + 68#64) 4 = 0) (allowed : op ∉ Opcode.disabledBytes)
    (enabled : readLE m (sp + 112#64) 4 = 4294967295#64) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + BitVec.ofNat 64 (handlerPlace op) ∧ t.fsBase = fs ∧
      (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 7 → i ≠ 14 → t.regs i = r i) ∧ t.mem = m) := by
  have open_ : noneClosed 4294967295#64 = true := by decide
  have first := classed (f := f) (fs := fs) linked code byte
  rw [ite_eq_right allowed] at first
  have weaker (h : CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩
      (Moved r m fs (evalEntry + BitVec.ofNat 64 (handlerPlace op)))) :
      CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (fun t =>
        t.pc = evalEntry + BitVec.ofNat 64 (handlerPlace op) ∧ t.fsBase = fs ∧
        (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 7 → i ≠ 14 → t.regs i = r i) ∧ t.mem = m) := by
    obtain ⟨safe, t, path, pc, tls, kept, same⟩ := h
    exact ⟨safe, t, path, pc, tls, fun i h0 h2 _ h14 => kept i h0 h2 h14, same⟩
  by_cases mid : 0x7e ≤ op ∧ op ≤ 0x99
  · rw [ite_eq_left mid] at first
    refine weaker (Moved.andThen first fun q g kept => ?_)
    have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
    have codeQ := (kept 6 (by decide) (by decide) (by decide)).trans code
    refine Moved.andThen (between linked room frameQ enabled open_) fun q2 g2 kept2 => ?_
    exact jumpTable linked table read ((kept2 6 (by decide) (by decide) (by decide)).trans codeQ)
      byte (by omega) (by omega)
  rw [ite_eq_right mid] at first
  have second := Moved.andThen first fun q g kept =>
    outside linked ((kept 6 (by decide) (by decide) (by decide)).trans code) byte
  by_cases separator : op = 0xab
  · subst separator
    exact weaker second
  rw [ite_eq_right separator] at second
  obtain ⟨safe, ⟨pcT, q, g, mT, fsT⟩, before, pcE, tls, kept, same⟩ :=
    Moved.andThen second fun q g kept => branch (live := true) linked room
      ((kept 5 (by decide) (by decide) (by decide)).trans frame)
      ((kept 6 (by decide) (by decide) (by decide)).trans code) byte enabled open_
  dsimp only at pcE tls kept same
  rw [ite_eq_left rfl] at pcE
  subst pcE tls same
  have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
  have codeQ := (kept 6 (by decide) (by decide) (by decide)).trans code
  by_cases low : op ≤ 0x60
  · obtain ⟨-, u, path, pcU, tlsU, keptU, memU⟩ := jumpUncounted (f := g) (fs := fsT) linked room
      table read frameQ codeQ low minimal
    exact ⟨safe, u, before.trans path, pcU, tlsU, fun i h0 h2 h7 h14 =>
      (keptU i h0 h2 h7 h14).trans (kept i h0 h2 h14), memU⟩
  · obtain ⟨-, u, path, pcU, tlsU, keptU, memU⟩ := Moved.andThen
      (running (f := g) (fs := fsT) linked codeQ byte (by omega)) fun q4 g4 kept4 =>
        jumpTable linked table read ((kept4 6 (by decide) (by decide) (by decide)).trans codeQ)
          byte (by omega) separator
    exact ⟨safe, u, before.trans path, pcU, tlsU, fun i h0 h2 _ h14 =>
      (keptU i h0 h2 h14).trans (kept i h0 h2 h14), memU⟩

/-- A conditional opcode goes to its handler even in a branch that does not
run. -/
theorem jumpConditional (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (cond : 0x63 ≤ op ∧ op ≤ 0x68)
    (enabled : readLE m (sp + 112#64) 4 = c) (closed : noneClosed c = false) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩
      (Moved r m fs (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have byte : op < 256 := by omega
  have first := classed (f := f) (fs := fs) linked code byte
  rw [ite_eq_right (allowedOutside op byte (by omega)), ite_eq_right (by omega)] at first
  refine Moved.andThen first fun q g kept => ?_
  have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
  have codeQ := (kept 6 (by decide) (by decide) (by decide)).trans code
  refine Moved.andThen (outside linked codeQ byte) fun q2 g2 kept2 => ?_
  have frame2 := (kept2 5 (by decide) (by decide) (by decide)).trans frameQ
  have code2 := (kept2 6 (by decide) (by decide) (by decide)).trans codeQ
  rw [ite_eq_right (by omega)]
  refine Moved.andThen (branch linked room frame2 code2 byte enabled closed) fun q3 g3 kept3 => ?_
  rw [ite_eq_right Bool.false_ne_true, ite_eq_left cond]
  exact jumpTable linked table read ((kept3 6 (by decide) (by decide) (by decide)).trans code2)
    byte (by omega) (by omega)

/-- Any other opcode is skipped in a branch that does not run. -/
theorem jumpSkipped (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (byte : op < 256)
    (cond : ¬(0x63 ≤ op ∧ op ≤ 0x68)) (allowed : op ∉ Opcode.disabledBytes)
    (separator : op ≠ 0xab)
    (enabled : readLE m (sp + 112#64) 4 = c) (closed : noneClosed c = false) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (Moved r m fs (evalEntry + 638)) := by
  have first := classed (f := f) (fs := fs) linked code byte
  rw [ite_eq_right allowed] at first
  refine Moved.andThen first fun q g kept => ?_
  have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
  have codeQ := (kept 6 (by decide) (by decide) (by decide)).trans code
  by_cases mid : 0x7e ≤ op ∧ op ≤ 0x99
  · rw [ite_eq_left mid]
    have step := between (f := g) (fs := fs) linked room frameQ enabled closed
    rwa [ite_eq_right Bool.false_ne_true] at step
  rw [ite_eq_right mid]
  refine Moved.andThen (outside linked codeQ byte) fun q2 g2 kept2 => ?_
  have frame2 := (kept2 5 (by decide) (by decide) (by decide)).trans frameQ
  have code2 := (kept2 6 (by decide) (by decide) (by decide)).trans codeQ
  rw [ite_eq_right separator]
  have step := branch (f := g2) (fs := fs) linked room frame2 code2 byte enabled closed
  rwa [ite_eq_right Bool.false_ne_true, ite_eq_right cond] at step

/-- The start of OP_CODESEPARATOR loads both pointers of the alternative
stack. The policy against the opcode is off. -/
theorem separatorStart (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64)
    (consensus : readLE m (sp + 104#64) 4 &&& 65536#64 = 0#64)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 1136, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1184 ∧ t.fsBase = fs ∧
      (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 8 → i ≠ 13 → i ≠ 15 → t.regs i = r i) ∧
      t.regs 0 = altLo ∧ t.regs 2 = altHi ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1136 = Piece.loop.base + 646 by decide]
  x86_steps 1 linked ex room [frame, first, last]
  split
  · exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun i h0 h2 h8 h13 h15 => by simp [put_apply, h0, h2, h8, h13, h15], rfl, rfl, rfl, rfl, rfl⟩
  · x86_steps 1 linked ex room [frame, first, last, consensus]
    rw [ite_eq_right (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun i h0 h2 h8 h13 h15 => by simp [put_apply, h0, h2, h8, h13, h15], rfl, rfl, rfl, rfl, rfl⟩

/-- OP_CODESEPARATOR is skipped too. Its code has already loaded both
pointers of the alternative stack. -/
theorem jumpSeparator (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (code : r 6 = word 0xab)
    (enabled : readLE m (sp + 112#64) 4 = c) (closed : noneClosed c = false)
    (consensus : readLE m (sp + 104#64) 4 &&& 65536#64 = 0#64)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 652 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.mem = m) := by
  have step := classed (f := f) (fs := fs) linked code (by decide)
  rw [ite_eq_right (allowedOutside 0xab (by decide) (by decide)), ite_eq_right (by decide)] at step
  have there := Moved.andThen step fun q g kept => outside linked
    ((kept 6 (by decide) (by decide) (by decide)).trans code) (by decide)
  rw [ite_eq_left rfl] at there
  obtain ⟨safe, ⟨pcT, q, g, mT, fsT⟩, before, pcE, tls, kept, same⟩ := there
  dsimp only at pcE tls kept same
  subst pcE tls same
  have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
  obtain ⟨-, ⟨pcU, q2, g2, mU, fsU⟩, path, pcE, tls, kept2, -, -, r13, r15, same⟩ :=
    separatorStart (f := g) (fs := fsT) linked room frameQ consensus first last
  dsimp only at pcE tls kept2 r13 r15 same
  subst pcE tls same
  have both (i : Nat) (h0 : i ≠ 0) (h2 : i ≠ 2) (h8 : i ≠ 8) (h13 : i ≠ 13) (h15 : i ≠ 15)
      (h14 : i ≠ 14) : q2 i = r i := (kept2 i h0 h2 h8 h13 h15).trans (kept i h0 h2 h14)
  have frame2 : q2 5 = sp + 1840#64 := (both 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans frame
  suffices rest : CheckedArrives p ⟨evalEntry + 1184, q2, g2, mU, fsU⟩ (fun t =>
      t.pc = evalEntry + 652 ∧ t.fsBase = fsU ∧ t.regs = q2 ∧ t.mem = mU) by
    obtain ⟨-, u, more, pcF, tlsF, regs, memF⟩ := rest
    refine ⟨safe, u, (before.trans path).trans more, pcF, tlsF, ?_, ?_, ?_, ?_, ?_, memF⟩ <;>
      rw [regs]
    · exact both 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact both 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact both 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact r13
    · exact r15
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1184 = Piece.loop.base + 694 by decide]
  x86_steps 1 linked ex room [frame2, enabled]
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 c) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = false from closed]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- A disabled opcode fails even in a branch that does not run. -/
theorem jumpDisabled (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (byte : op < 256)
    (off : op ∈ Opcode.disabledBytes)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 589, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 16)) := by
  have step := sorted (f := f) (fs := fs) linked code byte
  rw [ite_eq_left off] at step
  obtain ⟨safe, ⟨pcT, q, g, mT, fsT⟩, before, ⟨pcE, tls, kept, same⟩, clear⟩ := step
  replace clear := clear off
  dsimp only at pcE tls kept same clear
  subst pcE tls same
  have topQ := (kept 4 (by decide) (by decide) (by decide)).trans top
  have frameQ := (kept 5 (by decide) (by decide) (by decide)).trans frame
  have scriptQ := kept 12 (by decide) (by decide) (by decide)
  suffices rest : CheckedArrives p ⟨evalEntry + 1312, q, g, mT, fsT⟩
      (FailedAt fsT sp (q 12) altHi altLo (storeLE 4 mT err 16)) by
    obtain ⟨-, u, path, done⟩ := rest
    exact ⟨safe, u, before.trans path, scriptQ ▸ done⟩
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1312 = Piece.loop.base + 822 by decide]
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 2 linked ex room [topQ, frameQ, errAt, first, last, null, Bool.false_eq_true,
    ↓reduceIte] 854
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, topQ, frameQ, rfl, rfl, rfl,
    clear, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
