import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPop

/-!
  # Removing the public key at the RV64 CHECKSIG entry

  Checked claims:
  * The checked stack helper returns the actual top slice to the handler at +72.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The first checked nipN return supplies the public key from slot one. -/
def KeyRemoved (sig : List UInt8) (signature key : Script.Token) (a t : State) : Prop :=
  ∃ s, CheckedTrace permissions a s ∧ s.mem = checkFrame a.mem ∧
    CheckSigPop (btcdRV64OpcodeCheckSigBase + 72)
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
      (sliceCapacity signature.byteSize sig.length key.opcode) 1 s t

/-- Removing the public key is a checked trace from the actual handler call. -/
theorem KeyRemoved.trace (done : KeyRemoved sig signature key a t) :
    CheckedTrace permissions a t := by
  obtain ⟨_, enter, _, pop⟩ := done
  exact enter.trans pop.trace

/-- The reached engine and indexed slot supply the actual bytes of the
public key through its returned header. The signature remains on the stack. -/
theorem CheckSigCallFrom.removeKey {init : Nat → Word}
    (call : CheckSigCallFrom m init sig h signature key z a)
    (code : CheckSigCode a.mem) :
    ∃ t, KeyRemoved sig signature key a t := by
  obtain ⟨_, ⟨_, ⟨_, _, stack, g, _, _, _, _, vm⟩, fields⟩, pc, link, _, _, second, _⟩ := call
  obtain ⟨s, enter, atPop, ret, sp, sg, ptr, zero, mem⟩ :=
    enterCheckSig (sp := checkSigSP) (r := a.regs) code.handler.1 code.handler.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      (by rw [stack]; decide) (by rw [g]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [g, code.guard]; decide) vm ⟨by decide, readable (by decide)⟩
  rw [← pc] at enter
  rw [link] at mem
  have mem' : s.mem = checkFrame a.mem := mem
  have keep : Framed a.mem s.mem checkSigPopSP 1240 := mem' ▸ checkSigFramed _
  obtain ⟨t, pop⟩ := checkSigPop (d := 1)
    (data := sliceBase 0xc000 signature.byteSize sig.length key.opcode)
    (len := word key.data.length) (cap := sliceCapacity signature.byteSize sig.length key.opcode)
    (by decide) (link := btcdRV64OpcodeCheckSigBase + 72) (by decide)
    (enter.mapped code.nip.1 code.nip.2.1.2) code.nip.2.1
    atPop ret sp (sg.trans g) ptr zero
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans code.guard)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.1)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.2.1)
    (by
      unfold SliceAt
      rw [keep, keep, keep]
      · exact second.1
      all_goals apply separate <;> decide)
  exact ⟨t, s, enter, mem', pop⟩

/-- The original clear-flags caller removes the public key first. -/
theorem CheckSigCall.removeKey (call : CheckSigCall m i sig h signature key z a)
    (code : CheckSigCode a.mem) :
    ∃ t, KeyRemoved sig signature key a t :=
  CheckSigCallFrom.removeKey call code

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
