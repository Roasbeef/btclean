import BtcLean.Impl.ISA.RV64.LoopBlockFrame
import BtcLean.Impl.ISA.RV64.PushNumber

/-!
  # The opcodes that push a number, on RV64

  For OP_1NEGATE, OP_1 to OP_16 and OP_DEPTH the dispatcher calls PushInt and
  returns nil.

  Checked claim: the dispatcher does what the Script rule says for these 18
  opcodes. The premises about btcd are the linked code, the opcode table and the
  contract of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Opcode)
open BtcLean.Script.ScriptNum (encode)

set_option maxRecDepth 100000

/-- The dispatcher returns nil from this offset. -/
def ReturnsNil (off : Nat) : Prop :=
  off + 4 ≤ btcdRV64DispatchOpcode.size ∧ off % 2 = 0 ∧
    decodeBlock (region btcdRV64DispatchOpcode off 4) [4] 0 4 =
      some (.next (.addi 10 0 0) 2 (.exit (.addi 11 0 0) 2)) ∧ Resumes (off + 4)

/-- The kernel can check the block. -/
instance returnsNilDecidable (off : Nat) : Decidable (ReturnsNil off) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

variable {j : Job} {lib : Library} {op : UInt8} {v : Visit} {off back : Nat} {n : Int}
  {rule : StackRule} {p : Permissions} {I : Word → Prop} {r : Nat → Word} {m : Memory}

/-- The block clears the two words of the result. -/
theorem nil_run (h : ReturnsNil off)
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word (off + 4) ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.mem = m := by
  refine region_enter rfl image ex h.1 h.2.1 fun site eq mapped run => ?_
  subst eq
  have := checked_arrives_block (r := r) (post := fun t =>
    t.pc = btcdRV64DispatchOpcodeBase + word (off + 4) ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.mem = m) mapped [4] 0 4 _ h.2.2.1 rfl run (by
    simp only [Block.checkedPre, Need.some]
    refine ⟨trivial, trivial, _, .refl, ?_, rfl, rfl, rfl, rfl⟩
    simp [execute, word, BitVec.add_assoc, BitVec.ofNat_add])
  rw [show btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 off + BitVec.ofNat 64 0 =
    btcdRV64DispatchOpcodeBase + word off from BitVec.add_zero _] at this
  exact (BitVec.add_zero (btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 off)).symm ▸ this

/-- The dispatcher calls PushInt for the main stack of the engine `vm` and the number `n`. The call
returns to the offset `back`. -/
def CallsNumber (vm : Word) (back : Nat) (n : Int) (r : Nat → Word) (m : Memory) (t : State) :
    Prop :=
  t.pc = btcdRV64PushIntBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + word back ∧
    t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = BitVec.ofInt 64 n ∧
    t.mem = m

/-- A block that calls PushInt and returns nil. -/
theorem number_run (code : PushCode (ground j v m) lib) (h : Dispatches j.p v.I m)
    (deep : 120 ≤ j.need) (fee : j.H.charge 9 ≤ j.fee) (small : n.natAbs < 2 ^ 63)
    (given : Given (j.under 104) v m) (one : adds v.op = 1) (sp : r 2 = v.a.sp - word 104)
    (g : r 27 = v.g)
    (call : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩
      (CallsNumber j.pl.vm back n r m))
    (even : btcdRV64DispatchOpcodeBase + word back &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word back) (nil : ReturnsNil back)
    (same : OnStack j.ctx v.op rule)
    (value : rule v.data.bytes v.st.stack = .ok (encode n :: v.st.stack)) :
    Served j.p lib (AtLeave j v ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩)
      ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ := by
  have b := open_frame given
  obtain ⟨items, eq, stack, few⟩ := given.items
  change items.length + adds v.op ≤ j.pl.rows at few
  refine .block call fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, arg1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 arg1 mem1
  subst pc1 mem1
  have room : j.H.charge 9 ≤ j.H.room m1 := fee.trans given.enough
  have stage := b.stage.enter (d := j.need) (top := 48) le_rfl (by dsimp only; omega)
  refine pushInt (G := ground j v m1) (d := j.need) code
    ⟨rfl, by dsimp only; rw [link1]; exact even, g1.trans g,
      by dsimp only; rw [sp1, sp]; exact stage⟩
    deep stack (by change _ < j.pl.rows; omega) self1 arg1 small room fun t back spent push => ?_
  obtain ⟨pc2, sp2, g2⟩ := back
  dsimp only at pc2 sp2 g2 spent push
  rw [sp1, sp] at spent
  have b2 := b.step (o := 8) (n := 16) spent rfl (by decide) (by decide)
  obtain ⟨_, r2, m2⟩ := t
  dsimp only at pc2 sp2 g2 push b2
  rw [link1] at pc2
  subst pc2
  refine .block (nil_run nil (h.code.now b2.stage.frame) h.code.1)
    fun t ⟨pc3, sp3, g3, nil3, mem3⟩ => .done ?_
  have done := b2.pushed (j := j.under 104) (by rwa [Nat.zero_add]) eq push
  exact .stack nil.2.2.2 pc3 (sp3.trans (sp2.trans (sp1.trans sp)))
    (g3.trans (g2.trans (g1.trans g))) mem3 b2 rfl given same nil3 (by rw [value]; exact done)

private theorem numbers : ∀ i : Fin 16, leaf (UInt8.ofNat (81 + i)) = 462 ∧
    (landing (UInt8.ofNat (81 + i))).2.lookup 5 = some (word (81 + i)) := by decide +kernel

/-- The rule of an opcode that pushes a fixed number. -/
theorem number_rule (ctx : Context) (h : Opcode.ofByte op = .pushNumber n) :
    OnStack ctx op fun _ stack => .ok (encode n :: stack) := by
  rw [OnStack, h]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- A small number survives the conversion to 32 bits and back. -/
theorem low_word {k : Nat} (small : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word k)) = word k := by
  have low : BitVec.truncate 32 (word k) = BitVec.ofNat 32 k :=
    BitVec.eq_of_toNat_eq (by simp [word])
  rw [low, BitVec.signExtend_eq_setWidth_of_msb_false]
  · refine BitVec.eq_of_toNat_eq ?_
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
    simp only [decide_eq_false_iff_not]
    omega

/-- The rule of OP_DEPTH. -/
theorem depth_rule (ctx : Context) :
    OnStack ctx 116 fun _ stack => .ok (encode stack.length :: stack) := by
  rw [OnStack, show Opcode.ofByte 116 = .depth by decide]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- The block of OP_1NEGATE. -/
theorem negative_go {vm : Word}
    (code : Linked p I m (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode))
    (engine : Span p.readable vm 440) (self : r 10 = vm) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 410, r, m⟩
      (CallsNumber vm 424 (-1) r m) := by
  refine region_enter (isa_region btcdRV64DispatchOpcode 410 14).property code.2.2
    code.1 (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  subst eq
  exact ⟨byte_access (by rw [self]; simpa using engine.2 0 (by decide)), _, .refl, rfl, rfl, rfl,
    rfl, congrArg (· + 288) self, rfl, rfl⟩

/-- The block of OP_1 to OP_16. The switch leaves the opcode in register 5. -/
theorem small_go {vm : Word}
    (code : Linked p I m (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode))
    (engine : Span p.readable vm 440) (self : r 10 = vm) (low : 81 ≤ op.toNat)
    (high : op.toNat ≤ 96) (five : r 5 = word op.toNat) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 462, r, m⟩
      (CallsNumber vm 482 ((op.toNat : Int) - 0x50) r m) := by
  refine region_enter (isa_region btcdRV64DispatchOpcode 462 20).property code.2.2
    code.1 (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  subst eq
  refine ⟨byte_access (by rw [self]; simpa using engine.2 0 (by decide)), _, .refl, rfl, rfl,
    rfl, rfl, congrArg (· + 288) self, ?_, rfl⟩
  change r 5 + -80 &&& 255 = _
  rw [five, show ((op.toNat : Int) - 0x50) = ((op.toNat - 80 : Nat) : Int) by omega,
    BitVec.ofInt_natCast]
  generalize op.toNat = k at low high
  interval_cases k <;> rfl

/-- The block of OP_DEPTH for `k` items. -/
theorem depth_go {vm : Word} {k : Nat}
    (code : Linked p I m (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode))
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0) (self : r 10 = vm)
    (count : readLE m (vm + 296) 8 = word k) (few : k < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word 1240, r, m⟩
      (CallsNumber vm 1258 k r m) := by
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  refine region_enter (isa_region btcdRV64DispatchOpcode 1240 18).property code.2.2
    code.1 (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  subst eq
  rw [self]
  refine ⟨a296, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  change BitVec.signExtend 64 (BitVec.truncate 32 (readLE m (vm + 296) 8)) = _
  rw [count, BitVec.ofInt_natCast]
  exact low_word few

private theorem small_table (low : 81 ≤ op.toNat) (high : op.toNat ≤ 96) :
    leaf op = 462 ∧ (landing op).2.lookup 5 = some (word op.toNat) := by
  have table := numbers ⟨op.toNat - 81, by omega⟩
  rwa [show 81 + (op.toNat - 81) = op.toNat by omega, UInt8.ofNat_toNat] at table

/-- OP_1 to OP_16 share a block. -/
theorem small_leaf (low : 81 ≤ op.toNat) (high : op.toNat ≤ 96) : leaf op = 462 :=
  (small_table low high).1

/-- The switch leaves the opcode in register 5. -/
theorem Landed.small {vm : Word} {data : Multisig.Item} (h : Landed op vm data r)
    (low : 81 ≤ op.toNat) (high : op.toNat ≤ 96) : r 5 = word op.toNat := by
  obtain ⟨q, _, all⟩ := h
  rw [all 5 (by decide), settled, (small_table low high).2]
  rfl

/-- The dispatcher pushes the number for OP_1NEGATE. -/
theorem dispatch_negative (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → PushCode (ground j v m) lib) (deep : 120 ≤ j.need)
    (fee : j.H.charge 9 ≤ j.fee) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 79 := by
  refine dispatch_inline known (off := 410) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  have self := (regs.same (by rw [op]; decide) (by rw [op]; decide)).1
  have engine : Span j.p.readable j.pl.vm 440 := given.holds.engine.read
  exact number_run (n := -1) (back := 424) (code _ _ given.extra) h deep fee (by decide) given
    (by rw [op]; rfl) sp g (negative_go h.code engine self) (by decide) (by decide +kernel)
    (number_rule _ (by rw [op]; decide)) rfl

/-- The dispatcher pushes the number for OP_1 to OP_16. -/
theorem dispatch_small (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → PushCode (ground j v m) lib) (deep : 120 ≤ j.need)
    (fee : j.H.charge 9 ≤ j.fee) (low : 81 ≤ op.toNat) (high : op.toNat ≤ 96) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  refine dispatch_inline known (small_leaf low high) ?_
  rintro v ⟨_, r, m⟩ rfl ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  have self := (regs.same (by rintro e; rw [e] at high; simp at high)
    (by rintro e; rw [e] at high; simp at high)).1
  have engine : Span j.p.readable j.pl.vm 440 := given.holds.engine.read
  have five := regs.small low high
  refine number_run (n := (v.op.toNat : Int) - 0x50) (back := 482) (code _ _ given.extra) h deep
    fee (by omega) given
    (ite_eq_left ⟨high, fun e => by rw [e] at low; exact absurd low (by decide)⟩) sp g
    (small_go h.code engine self low high five) (by decide) (by decide +kernel)
    (number_rule _ ?_) rfl
  simp only [Opcode.ofByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- The dispatcher pushes the number of the items for OP_DEPTH. -/
theorem dispatch_depth (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → PushCode (ground j v m) lib) (deep : 120 ≤ j.need)
    (fee : j.H.charge 9 ≤ j.fee) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 116 := by
  refine dispatch_inline known (off := 1240) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  have self := (regs.same (by rw [op]; decide) (by rw [op]; decide)).1
  have engine := given.holds.engine
  have few := given.small.1
  change v.st.stack.length + v.st.altStack.length + adds v.op ≤ j.pl.rows at few
  have large : 1003 ≤ j.pl.rows ∧ j.pl.rows < 2 ^ 31 := ⟨engine.wide.1, engine.short⟩
  obtain ⟨items, eq, stack, _⟩ := given.items
  have count : readLE m (j.pl.vm + 296) 8 = word v.st.stack.length := by
    rw [eq, List.length_map]
    exact stack.1
  exact number_run (n := v.st.stack.length) (back := 1258) (code _ _ given.extra) h deep
    fee (by omega) given (by rw [op]; rfl) sp g
    (depth_go h.code engine.read engine.lined.1 self count (by omega)) (by decide)
    (by decide +kernel) (op ▸ depth_rule _) rfl

end BtcLean.Impl.ISA.RV64.Loop
