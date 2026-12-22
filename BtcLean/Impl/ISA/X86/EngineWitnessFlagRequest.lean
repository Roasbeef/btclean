import BtcLean.Impl.ISA.X86.EngineWitnessFlagDispatch

/-!
  # The x86-64 hash pop with consensus flags

  The charged handler calls nipN on slot two and saves the popped
  slice for the digest operation. We use the actual call and live
  duplicate from the flagged path.

  Checked claims:
  * The checked handler requests a result array for the selected key.
  * The request comes from the dispatch on the same memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate initial)
open RV64.NewEngine (SliceAt)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v : State}

/-- The charged hash handler pops the duplicated slice and reaches
runtime.newobject with the original public key saved in its frame. -/
theorem Dispatched.request (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ out, AtRequest sig signature key v out ∧
      SliceAt out.mem (window 0 + 288) (window 2) 2 1003 := by
  obtain ⟨_, _, _, _, fields, _, call⟩ := path.call
  have image : ParserImage permissions live m old 0x6000 := DigestLayout.parserIn ok
  have guardAt : readLE m (0x6000 + 16) 8 = 0x7000 := ok.readField (i := 6) rfl
  have code := (DigestLayout.codeIn (a := btcdAMD64OpcodeHash160Base)
    (bytes := btcdAMD64OpcodeHash160) ok 31 rfl (by decide +kernel)).after call.kept
  have helper := DigestLayout.codeIn (a := btcdAMD64NipNBase) (bytes := btcdAMD64NipN)
    ok 39 rfl (by decide +kernel)
  have thread : v.regs 14 = 0x6000 := call.thread.1
  have guard : readLE v.mem (v.regs 14 + 16) 8 = 0x7000 := by
    rw [thread]
    exact (call.kept _ _ image.guard image.apart).trans guardAt
  have head : SliceAt v.mem (window 0 + 288) (window 2) (word (2 + 1)) 1003 :=
    ⟨(call.engine 288 8 (by decide)).trans fields.header.1,
      (call.engine 296 8 (by decide)).trans fields.header.2.1,
      (call.engine 304 8 (by decide)).trans fields.header.2.2⟩
  have space : UserSpan permissions.writable hashFrame 448 := writable (by decide) (by decide)
  have engine : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have nip := helper.after call.kept
  obtain ⟨t, pop⟩ := hashPop code.1 code.2.1 nip.1 nip.2.1 space (readable (by decide))
    engine.1.2.1 engine.2.1 (readable (by decide)) frameApart
    (separate (by decide) (by decide) (by decide))
    (by rw [thread]; exact readable (by decide))
    (by rw [thread]; exact separate (by decide) (by decide) (by decide))
    (by rw [guard]; decide) (by rw [guard]; decide) call.pc call.top call.receiver
    head (by decide) path.copy.header
  obtain ⟨out, req⟩ := pop.allocate code.1 code.2.1 space
  exact ⟨out, req, req.head frameApart head⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
