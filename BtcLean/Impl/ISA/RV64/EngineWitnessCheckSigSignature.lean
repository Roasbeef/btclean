import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigKey

/-!
  # Recovering the signature on RV64

  Checked claims:
  * The second indexed pop receives slot zero and returns its three words.
  * The call resumes at +94 with an empty main stack.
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

/-- The second pop returns the original signature header at +94.
The preceding call and the saved key belong to the same trace. -/
def CheckSigPopped (sig : List UInt8) (signature key : Script.Token) (a out : State) : Prop :=
  ∃ t s, KeyRemoved sig signature key a t ∧ CheckedTrace permissions t s ∧
    s.mem = beforeSignature a.mem
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
      (sliceCapacity signature.byteSize sig.length key.opcode) ∧
    CheckSigPop (btcdRV64OpcodeCheckSigBase + 94)
      (sliceBase 0xc000 0 sig.length signature.opcode) (word signature.data.length)
      (sliceCapacity 0 sig.length signature.opcode) 0 s out

/-- The nil test after the first pop selects the path saving all
three key words and calling nipN at index zero on the remaining signature. -/
theorem KeyRemoved.removeSignatureFrom {init : Nat → Word} (done : KeyRemoved sig signature key a t)
    (call : CheckSigCallFrom m init sig h signature key z a) (code : CheckSigCode a.mem) :
    ∃ out, CheckSigPopped sig signature key a out := by
  obtain ⟨_, entry, _, _, _, first, _⟩ := call
  obtain ⟨_, _, frame, _, _, _, _, _, pc, top, thread, mem, data, len, cap, nil, _⟩ := id done
  rw [frame] at mem
  have mem' : t.mem = afterKey a.mem := mem
  obtain ⟨s, path, atPop, ra, sp, sg, ptr, zero, heap⟩ :=
    callSignaturePop (r := t.regs) (vm := window 0)
      (done.trace.mapped code.handler.1 code.handler.2.1.2) code.handler.2.1
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) top nil ⟨by decide, readable (by decide)⟩
      (by rw [mem']; exact afterKey_stack _)
  rw [← pc] at path
  rw [mem', data, len, cap] at heap
  have heap' : s.mem = beforeSignature a.mem
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
      (sliceCapacity signature.byteSize sig.length key.opcode) := heap
  have keep {x : Word} {n : Nat} (lo : DisjointRead checkSigPopSP 1240 x n)
      (depth : DisjointRead (window 0 + 296) 8 x n) :
      readLE s.mem x n = readLE a.mem x n := by
    rw [heap', beforeSignature_read a.mem lo depth]
  have run : CheckedTrace permissions a s := done.trace.trans path
  obtain ⟨out, pop⟩ := checkSigPop (d := 0)
    (data := sliceBase 0xc000 0 sig.length signature.opcode)
    (len := word signature.data.length) (cap := sliceCapacity 0 sig.length signature.opcode)
    (by decide) (link := btcdRV64OpcodeCheckSigBase + 94) (by decide)
    (run.mapped code.nip.1 code.nip.2.1.2) code.nip.2.1 atPop ra sp (sg.trans thread) ptr zero
    (by
      rw [keep]
      · exact code.guard
      all_goals apply separate <;> decide)
    (by
      rw [keep]
      · exact entry.2.2.header.1
      all_goals apply separate <;> decide)
    (by rw [heap']; exact beforeSignature_depth _)
    (by
      unfold SliceAt
      rw [keep, keep, keep]
      · exact first.1
      all_goals apply separate <;> decide)
  exact ⟨out, t, s, done, path, heap', pop⟩

/-- The original caller removes the signature after the public key. -/
theorem KeyRemoved.removeSignature (done : KeyRemoved sig signature key a t)
    (call : CheckSigCall m i sig h signature key z a) (code : CheckSigCode a.mem) :
    ∃ out, CheckSigPopped sig signature key a out :=
  KeyRemoved.removeSignatureFrom done call code

/-- The trace from the opcode call includes both linked return instructions. -/
theorem CheckSigPopped.trace (done : CheckSigPopped sig signature key a out) :
    CheckedTrace permissions a out := by
  obtain ⟨_, _, first, second, _, pop⟩ := done
  exact (first.trace.trans second).trans pop.trace

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
