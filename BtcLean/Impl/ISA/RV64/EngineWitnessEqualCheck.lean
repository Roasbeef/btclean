import BtcLean.Impl.ISA.RV64.EngineWitnessEqualPlaced
import BtcLean.Impl.ISA.RV64.ExecuteEqualVerify

/-!
  # Reaching PopBool in the RV64 verification helper

  Checked claims:
  * The actual opcodeEqual return selects abstractVerify with
    code twenty-one and the live OP_EQUALVERIFY record.
  * Both calls preserve the published stack, the receiver and
    all earlier caller links outside the spill words.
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


/-- The helper reserves 72 bytes below the wrapper stack. -/
def checkSP : Word := verifySP + (-72)

/-- The PopBool and nipN frames reserve 160 more bytes. -/
def checkPopSP : Word := checkSP + (-160)

/-- abstractVerify saves the linked return address, the actual
OP_EQUALVERIFY record and error code twenty-one. -/
def checkSaved (m : Memory) : Memory :=
  abstractFrame m checkSP (btcdRV64OpcodeEqualVerifyBase + 68)
    (record btcdRV64OpcodesBase 136) 21

/-- The stores stay within the helper's local and incoming argument area. -/
theorem checkFramed (m : Memory) : Framed m (checkSaved m) checkSP 104 := by
  unfold checkSaved abstractFrame
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The checked calls to the verification helper and to PopBool
reach the intended stack receiver with the original goroutine. -/
def CheckCall (out t : State) : Prop :=
  (∃ u, CheckedTrace permissions out u ∧ u.pc = btcdRV64AbstractVerifyBase ∧
    u.regs 1 = btcdRV64OpcodeEqualVerifyBase + 68 ∧
    u.regs 10 = record btcdRV64OpcodesBase 136 ∧ u.regs 11 = window 0 ∧ u.regs 12 = 21 ∧
    CheckedTrace permissions u t) ∧
  t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 54 ∧
  t.regs 2 = checkSP ∧ t.regs 27 = 0x6000 ∧ t.regs 10 = window 0 + 288 ∧
  t.mem = checkSaved out.mem

/-- Both calls form a checked path from the returned equality handler. -/
theorem CheckCall.trace (call : CheckCall out t) : CheckedTrace permissions out t := by
  obtain ⟨⟨_, first, _, _, _, _, _, second⟩, _⟩ := call
  exact first.trans second

/-- The nil error reaches the verification helper's checked PopBool call. -/
theorem PlacedEqual.verify (done : PlacedEqual m sig h signature key v s out)
    (code : EqualCode out.mem) (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ t, CheckCall out t := by
  obtain ⟨_, _, _, pc, top, thread, nil, _⟩ := done.path
  obtain ⟨u, enter, start, ra, sp, g, opcode, vm, err, mem⟩ :=
    callVerify code.handler.1 code.handler.2.1 top nil done.saved.1 done.saved.2.1
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
  rw [← pc] at enter
  obtain ⟨t, path, atPop, link, stack, tg, ptr, heap⟩ :=
    enterVerify (r := u.regs) (sp := checkSP) (enter.mapped code.verify.1 code.verify.2.1.2)
      code.verify.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) (by rw [sp]; decide)
      (by rw [g, thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [g, thread, mem, guard]; decide)
      (by rw [vm]; exact ⟨by decide, readable (by decide)⟩)
  rw [← start] at path
  rw [vm] at ptr
  rw [mem, ra, opcode, err] at heap
  exact ⟨t, ⟨u, enter, start, ra, opcode, vm, err, path⟩,
    atPop, link, stack, tg.trans (g.trans thread), ptr, heap⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
