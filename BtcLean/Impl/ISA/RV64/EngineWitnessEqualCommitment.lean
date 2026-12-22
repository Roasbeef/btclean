import BtcLean.Impl.ISA.RV64.EngineWitnessEqualPop

/-!
  # Removing the locking script's twenty-byte commitment

  Checked claims:
  * The linked wrapper calls opcodeEqual at its original target
    and supplies the same engine.
  * The first nipN returns the actual locking script slice with
    length twenty and capacity twenty-two.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The wrapper call and first pop reach the equality handler at +64. -/
def CommitmentRemoved (v t : State) : Prop :=
  ∃ z s, CheckedTrace permissions v z ∧ z.pc = btcdRV64OpcodeEqualBase ∧
    z.regs 1 = btcdRV64OpcodeEqualVerifyBase + 54 ∧
    CheckedTrace permissions z s ∧ s.mem = equalFrame v.mem ∧
    OperandPop (btcdRV64OpcodeEqualBase + 64) 0x9003 22 3 s t

/-- The verified dispatcher call and the fourth slice supply all
inputs of the two guarded prologues and the first checked removal. -/
theorem EqualCallFrom.commitment {init : Nat → Word}
    (call : EqualCallFrom m init sig h signature key w v)
    (code : EqualCode v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ t, CommitmentRemoved v t := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, pc, link, _, items, _⟩ := call
  obtain ⟨_, ⟨_, _, stack, g, op, nil, _, _, vm⟩, fields⟩ := entry
  obtain ⟨z, enter, inner, ra, top, thread, arg, mem⟩ :=
    enterEqualVerify (sp := verifySP) (r := v.regs) code.handler.1 code.handler.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      (by rw [stack]; decide) (by rw [g]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [g, guard]; decide)
  rw [← pc] at enter
  rw [link, op, nil, vm] at mem
  have mem' : z.mem = verifyFrame v.mem := mem
  have lower : readLE z.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [mem', verifyFramed v.mem _ _ (separate (by decide) (by decide) (by decide)), guard]
  obtain ⟨s, first, atPop, ret, sp, sg, ptr, zero, heap⟩ :=
    enterEqual (sp := equalSP) (r := z.regs)
      (enter.mapped code.equal.1 code.equal.2.1.2) code.equal.2.1
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) (by rw [top]; decide)
      (by rw [thread, g]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, g, lower]; decide) (arg.trans vm) ⟨by decide, readable (by decide)⟩
  rw [← inner] at first
  rw [mem', ra] at heap
  have heap' : s.mem = equalFrame v.mem := heap
  have keep : Framed v.mem s.mem nipSP 352 := heap' ▸ equalFramed _
  obtain ⟨t, pop⟩ := operandPop (d := 3) (data := 0x9003) (cap := 22) (by decide)
    (link := btcdRV64OpcodeEqualBase + 64) (by decide)
    (CheckedTrace.mapped (enter.trans first) code.nip.1 code.nip.2.1.2) code.nip.2.1
    atPop ret sp (sg.trans (thread.trans g)) ptr zero
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans guard)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.1)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.2.1)
    (by
      obtain ⟨value, len, capacity⟩ := items.2.1
      unfold SliceAt
      rw [keep, keep, keep]
      · exact ⟨value, len, capacity⟩
      all_goals apply separate <;> decide)
  exact ⟨t, z, s, enter, inner, ra, first, heap', pop⟩

/-- The clear-flags caller first removes the locking commitment. -/
theorem EqualCall.commitment (call : EqualCall m i sig h signature key w v)
    (code : EqualCode v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ t, CommitmentRemoved v t :=
  EqualCallFrom.commitment call code guard


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
