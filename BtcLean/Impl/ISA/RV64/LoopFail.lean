import BtcLean.Impl.ISA.RV64.LoopError

/-!
  # The end of an error in btcd's RV64 dispatcher

  After a block has its message, it stores the error code and the message in its
  frame, calls the conversion and returns the error interface.

  Checked claims:
  * The end of such a block returns an error that is not nil.
  * OP_RETURN, the reserved opcodes and the invalid opcodes return an error, as
    the Script rule says.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Avoids Body Ground ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData Names Permitted record rvData word)
open BtcLean.Script (Opcode ScriptError)

set_option maxRecDepth 100000

/-- From offset `off` the block stores the error value and calls the conversion,
which returns to offset `next`. -/
def Fills (off next : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f : Word),
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size → r 2 = f →
    Span p.writable f 152 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧
        t.regs 1 = btcdRV64DispatchOpcodeBase + word next ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = f + word 80 ∧
        ∃ a b c, t.mem = puts m f [(80, 8, a), (88, 8, b), (96, 8, c)]

/-- From offset `off` the block returns the interface of a script error. The
link is restored at offset `back`. -/
def Ends (off back : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory),
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size →
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word back ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m

/-- From offset `off` the block passes a constant string and the name of the
opcode to the concatenation, which returns to offset `next`. -/
def AsksTwo (off next : Nat) (text len : Word) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (entry : Word),
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size → r 11 = entry →
    DataAccess p.readable (entry + 8) 8 → DataAccess p.readable (entry + 16) 8 →
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConcatString2TrampolineBase ∧
        t.regs 1 = btcdRV64DispatchOpcodeBase + word next ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = text ∧ t.regs 12 = len ∧
        t.regs 13 = readLE m (entry + 8) 8 ∧
        t.regs 14 = readLE m (entry + 16) 8 ∧ t.mem = m

variable {j : Job} {lib : Library} {v : Visit} {m0 m : Memory} {r : Nat → Word} {op : UInt8}
  {off next last back cost : Nat} {l : List (Nat × Word)} {e : ScriptError} {pc : Word}
  {r0 : Nat → Word}

/-- A record of the opcode table is aligned. -/
theorem record_lined {base : Word} (lined : base.toNat % 8 = 0) :
    (record base op).toNat % 8 = 0 := by
  rw [record, BitVec.toNat_add, BitVec.toNat_mul, show (32 : Word).toNat = 32 from rfl]
  omega

/-- A block with its message returns an error. -/
theorem fail_tail (h : Dispatches j.p v.I m0) (code : ErrorCode (ground j v m0) lib)
    (b : Body (ground j v m0) (v.a.sp - word 104) j.need 104 40 (home (ground j v m0)) m0 cost
      [(0, readLE m0 (v.a.sp - word 104) 8)] m)
    (fills : Fills off next) (ends : Ends next back) (resumes : Resumes back)
    (even : btcdRV64DispatchOpcodeBase + word next &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word next)
    (sp : r 2 = v.a.sp - word 104) (g : r 27 = v.g)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e)
    (given : Given (j.under 104) v m0) (fee : cost + j.H.charge 24 ≤ j.fee) :
    Served j.p lib (AtLeave j v ⟨pc, r0, m0⟩)
      ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ := by
  have enough : j.fee ≤ j.H.room m0 := given.enough
  refine .block (fills _ _ _ _ (h.code.now b.stage.frame) h.code.1 sp b.low.2.1 b.low.2.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, type1, value1, x, y, z, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 type1 value1 mem1
  subst pc1
  let error : Segwit.Fields := [(80, 8, x), (88, 8, y), (96, 8, z)]
  have b1 := b.puts (st := error) (q := [(0, readLE m0 (v.a.sp - word 104) 8)]) (by decide) rfl rfl
  rw [show puts m (v.a.sp - word 104) error = m1 from mem1.symm] at b1
  refine b1.box code.box link1 even sp1 type1 value1 rfl (by decide) rfl (by decide) (by decide)
    (fee.trans enough) fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 _ => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  refine .block (ends _ _ _ (h.code.now b2.stage.frame) h.code.1)
    fun t ⟨pc3, sp3, g3, bad, mem3⟩ => .done ?_
  refine .of resumes pc3 (sp3.trans sp2) (g3.trans (g2.trans (g1.trans g))) mem3 b2 rfl ?_
  rw [rule, bad]
  exact b2.failed (j := j.under 104) fee (by decide)

/-- Decode the end of an error block. -/
macro "error_end " start:num len:num : tactic => `(tactic| (
  intro p r m image run
  refine region_enter (isa_region btcdRV64DispatchOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Decode the stores of an error block. -/
macro "error_fill " start:num len:num : tactic => `(tactic| (
  intro p r m f image run stack write align
  refine region_enter (isa_region btcdRV64DispatchOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩))

/-- Decode a block that loads the name of the opcode and joins two strings. -/
macro "error_two " start:num len:num : tactic => `(tactic| (
  intro p r m entry image run at_ name size
  refine region_enter (isa_region btcdRV64DispatchOpcode $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  simp only [at_]
  subst eq
  exact ⟨name, size, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

private theorem return_fills : Fills 880 910 := by error_fill 880 30

private theorem return_ends : Ends 910 920 := by error_end 910 10

private theorem reserved_asks : AsksTwo 1708 1730 0x5a5863 35 := by error_two 1708 22

private theorem reserved_fills : Fills 1730 1752 := by error_fill 1730 22

private theorem reserved_ends : Ends 1752 1762 := by error_end 1752 10

private theorem invalid_asks : AsksTwo 3134 3156 0x5a480d 34 := by error_two 3134 22

private theorem invalid_fills : Fills 3156 3178 := by error_fill 3156 22

private theorem invalid_ends : Ends 3178 3188 := by error_end 3178 10

/-- An opcode whose block joins two strings returns an error. -/
theorem fail_two {text len : Word} (h : Dispatches j.p v.I m0)
    (code : ErrorCode (ground j v m0) lib) (known : InData rvData text len)
    (short : len.toNat ≤ 40) (asks : AsksTwo off next text len) (fills : Fills next last)
    (ends : Ends last back) (resumes : Resumes back)
    (even : btcdRV64DispatchOpcodeBase + word next &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word next)
    (even' : btcdRV64DispatchOpcodeBase + word last &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word last)
    (sp : r 2 = v.a.sp - word 104) (g : r 27 = v.g)
    (self : r 11 = record btcdRV64OpcodesBase v.op)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e)
    (given : Given (j.under 104) v m0)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Served j.p lib (AtLeave j v ⟨pc, r0, m0⟩)
      ⟨btcdRV64DispatchOpcodeBase + word off, r, m0⟩ := by
  have b := open_frame given
  have enough : j.fee ≤ j.H.room m0 := given.enough
  have slot (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess j.p.readable (record btcdRV64OpcodesBase v.op + o) 8 :=
    Spend.rvSlot (h.table.read v.op) (record_lined h.table.lined) fits (by decide) even
  obtain ⟨name, _, size⟩ := code.names v.op
  refine .block (asks _ _ _ _ h.code.2.2 h.code.1 self (slot 8 (by decide) (by decide))
    (slot 16 (by decide) (by decide)))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, buf1, text1, len1, name1, size1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 buf1 text1 len1 name1 size1 mem1
  subst pc1 mem1
  have total : (r1 12).toNat + (r1 14).toNat ≤ 128 := by
    rw [len1, size1]
    change (readLE m1 (record btcdRV64OpcodesBase v.op + 16) 8).toNat ≤ 22 at size
    omega
  have pay := fee _ total
  refine b.two code link1 even (sp1.trans sp) buf1 (by rw [text1, len1]; exact known)
    (by rw [name1, size1]; exact name) rfl (by decide) (by decide)
    (by change 0 + j.H.charge _ ≤ j.H.room m1; omega)
    fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  exact fail_tail h code b2 fills ends resumes even' sp2 (g2.trans (g1.trans g)) rule given
    (by rw [Nat.zero_add]; exact pay)

private theorem reserved_table : ∀ op ∈ [(80 : UInt8), 98, 101, 102, 137, 138],
    leaf op = 1708 ∧ op ≠ 97 ∧ op ≠ 105 ∧
      (Opcode.ofByte op = .invalid ∨ Opcode.ofByte op = .verIf) := by
  decide +kernel

private theorem invalid_table : ∀ i : Fin 69, leaf (UInt8.ofNat (187 + i)) = 3134 ∧
    Opcode.ofByte (UInt8.ofNat (187 + i)) = .invalid := by decide +kernel

/-- An invalid opcode fails in every branch that reaches the dispatcher. -/
theorem bad_rule (given : Given j v m)
    (kind : Opcode.ofByte v.op = .invalid ∨ Opcode.ofByte v.op = .verIf) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .badOpcode := by
  rcases kind with kind | kind
  · rw [(given.executed (by rw [kind]; rfl)).2, kind]
    rfl
  · simp only [opcodeRule, kind, Script.Interpreter.execute, Script.Interpreter.conditional,
      ite_self]

/-- The reserved opcodes return an error. -/
theorem dispatch_reserved (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee)
    (one : op ∈ [(80 : UInt8), 98, 101, 102, 137, 138]) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  obtain ⟨at_, nop, verify, kind⟩ := reserved_table op one
  refine dispatch_inline known at_ ?_
  rintro v ⟨_, r, m⟩ rfl ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  exact fail_two (known _ _ given.extra) (code _ _ given.extra)
    (by unfold InData; decide +kernel) (by decide) reserved_asks reserved_fills reserved_ends
    (by decide +kernel) (by decide) (by decide) sp g (regs.same nop verify).2.1
    (bad_rule (j := j.under 104) given kind) given fee

/-- The opcodes above OP_CHECKSIGADD return an error. -/
theorem dispatch_invalid (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (high : 187 ≤ op.toNat) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  have small := op.toNat_lt
  have table := invalid_table ⟨op.toNat - 187, by omega⟩
  rw [show 187 + (op.toNat - 187) = op.toNat by omega, UInt8.ofNat_toNat] at table
  refine dispatch_inline known table.1 ?_
  rintro v ⟨_, r, m⟩ rfl ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  exact fail_two (known _ _ given.extra) (code _ _ given.extra)
    (by unfold InData; decide +kernel) (by decide) invalid_asks invalid_fills invalid_ends
    (by decide +kernel) (by decide) (by decide) sp g
    (regs.same (by rintro e; rw [e] at high; simp at high)
      (by rintro e; rw [e] at high; simp at high)).2.1
    (bad_rule (j := j.under 104) given (.inl table.2)) given fee

/-- OP_RETURN returns an error. -/
theorem dispatch_return (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (fee : j.H.charge 24 ≤ j.fee) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 106 := by
  refine dispatch_inline known (off := 880) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .opReturn := by
    have := (given.executed (by rw [op]; decide)).2
    refine this.trans ?_
    rw [op]
    rfl
  exact fail_tail (known _ _ given.extra) (code _ _ given.extra) (open_frame given) return_fills
    return_ends (by decide +kernel) (by decide) sp g rule given (by omega)

end BtcLean.Impl.ISA.RV64.Loop
