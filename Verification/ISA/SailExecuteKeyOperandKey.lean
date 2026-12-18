import SailExecuteKeyOperandPop

/-!
  # The first CHECKSIG pop reads the public key

  The linked entry stores its return link and spills the
  engine pointer before calling nipN.

  Checked claims:
  * The paired call returns to the handler at +72 with the
    original key and decremented depth.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open EngineWitness (separate writable)
open Tokenizer (sliceCapacity sliceBase)
open BtcLean.Impl.ISA.Scan (Framed)
open NewEngine (SliceAt)
open EngineWitness.KeyHash (CheckSigCall CheckSigCode KeyRemoved checkSigSP checkSigPopSP
  checkSigFramed checkFrame)
open Execute (enterCheckSig)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {z a : State}

/-- The measured call to the stack helper and its paired RET
connect the same two handler states. -/
def OperandCall (link : Word) (a t : State) : Prop :=
  CheckedTrace operandPolicy a t ∧ t.pc = link ∧
    ∃ s, Relation.ReflTransGen (PairedIn ram OperandImages) a s ∧
      s.pc = btcdRV64NipNBase ∧ s.regs 1 = link ∧ PairedReturnIn ram OperandImages s (· = t)

/-- The second push provides the key through the measured
handler frame and the first paired pop. -/
theorem popKey (call : CheckSigCall m i sig h signature key z a)
    (code : CheckSigCode a.mem) :
    ∃ t, KeyRemoved sig signature key a t ∧
      OperandCall (btcdRV64OpcodeCheckSigBase + 72) a t := by
  have loaded := operandLoaded code
  obtain ⟨ex, image, _⟩ := loaded _ _ .handler
  obtain ⟨_, ⟨_, ⟨_, _, stack, g, _, _, _, _, vm⟩, fields⟩,
    pc, link, _, _, second, _⟩ := call
  obtain ⟨s, enter, atPop, ret, sp, sg, ptr, zero, mem⟩ :=
    enterCheckSig (sp := checkSigSP) (r := a.regs) (p := operandPolicy)
      image (member_access .handler ex)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      (by rw [stack]; decide) (by rw [g]; exact ⟨by decide, below (by decide)⟩)
      (by rw [g, code.guard]; decide) vm ⟨by decide, heapRead (by decide) (by decide)⟩
  rw [← pc] at enter
  rw [link] at mem
  have mem' : s.mem = checkFrame a.mem := mem
  have keep : Framed a.mem s.mem checkSigPopSP 1240 := mem' ▸ checkSigFramed _
  obtain ⟨t, pop, returned, paired⟩ := popOperand (d := 1)
    (data := sliceBase 0xc000 signature.byteSize sig.length key.opcode)
    (len := word key.data.length) (cap := sliceCapacity signature.byteSize sig.length key.opcode)
    (by decide) (link := btcdRV64OpcodeCheckSigBase + 72) (by decide)
    (loaded.after enter)
    atPop ret sp (sg.trans g) ptr zero
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans code.guard)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.1)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.2.1)
    (by
      unfold SliceAt
      rw [keep, keep, keep]
      · exact second.1
      all_goals apply separate <;> decide)
  obtain ⟨path, before⟩ := operandStep loaded enter (by rw [atPop]; decide)
  exact ⟨t, ⟨s, path, mem', pop⟩, enter.trans returned, pop.2.2.2.2.2.1,
    s, before, atPop, ret, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.popKey

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
