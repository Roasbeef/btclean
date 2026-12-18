import SailExecuteKeyOperandKey

/-!
  # The second CHECKSIG pop reads the signature

  Use the paired first return to recover the engine pointer.
  Its frame keeps the earlier key while the stack count falls
  to zero.

  Checked claims:
  * The second pop returns the original signature to +94
    under the paired execution policy.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (below)
open EngineWitness (separate writable)
open Tokenizer (sliceCapacity sliceBase)
open NewEngine (SliceAt)
open EngineWitness.KeyHash (CheckSigCall CheckSigCode CheckSigPopped KeyRemoved checkSigPopSP
  afterKey afterKey_stack beforeSignature beforeSignature_depth beforeSignature_read)
open Execute (callSignaturePop)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {z a t : State}

/-- The first pop's exact result feeds the signature call and
returns its measured signature slice. -/
theorem popSignature (done : KeyRemoved sig signature key a t)
    (firstPop : OperandCall (btcdRV64OpcodeCheckSigBase + 72) a t)
    (call : CheckSigCall m i sig h signature key z a) (code : CheckSigCode a.mem) :
    ∃ out, CheckSigPopped sig signature key a out ∧
      OperandCall (btcdRV64OpcodeCheckSigBase + 94) t out := by
  have loaded := (operandLoaded code).after firstPop.1
  obtain ⟨ex, image, _⟩ := loaded _ _ .handler
  obtain ⟨_, entry, _, _, _, first, _⟩ := call
  obtain ⟨_, _, frame, _, _, _, _, _, pc, top, thread, mem, data, len, cap, nil, _⟩ := id done
  rw [frame] at mem
  have mem' : t.mem = afterKey a.mem := mem
  obtain ⟨s, path, atPop, ra, sp, sg, ptr, zero, heap⟩ :=
    callSignaturePop (p := operandPolicy) (r := t.regs) (vm := EngineWitness.window 0)
      image (member_access .handler ex)
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) top nil ⟨by decide, below (by decide)⟩
      (by rw [mem']; exact afterKey_stack _)
  rw [← pc] at path
  rw [mem', data, len, cap] at heap
  have heap' : s.mem = beforeSignature a.mem
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
      (sliceCapacity signature.byteSize sig.length key.opcode) := heap
  have keep {x : Word} {n : Nat} (lo : DisjointRead checkSigPopSP 1240 x n)
      (depth : DisjointRead (EngineWitness.window 0 + 296) 8 x n) :
      readLE s.mem x n = readLE a.mem x n := by
    rw [heap', beforeSignature_read a.mem lo depth]
  obtain ⟨out, pop, returned, paired⟩ := popOperand (d := 0)
    (data := sliceBase 0xc000 0 sig.length signature.opcode)
    (len := word signature.data.length) (cap := sliceCapacity 0 sig.length signature.opcode)
    (by decide) (link := btcdRV64OpcodeCheckSigBase + 94) (by decide)
    (loaded.after path) atPop ra sp (sg.trans thread) ptr zero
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
  obtain ⟨trace, before⟩ := operandStep loaded path (by rw [atPop]; decide)
  exact ⟨out, ⟨t, s, done, trace, heap', pop⟩, path.trans returned, pop.2.2.2.2.2.1,
    s, before, atPop, ra, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.popSignature

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
