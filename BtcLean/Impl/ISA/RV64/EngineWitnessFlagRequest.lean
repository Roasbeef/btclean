import BtcLean.Impl.ISA.RV64.EngineWitnessFlagDispatch

/-!
  # The RV64 hash pop with consensus flags

  The charged handler calls nipN on slot two and saves the popped
  slice for the digest operation. We use the actual call and live
  duplicate from the flagged path.

  Checked claims:
  * The checked handler requests a result array for the selected key.
  * The request comes from the dispatch on the same memory.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v : State}

/-- The charged hash handler pops the duplicated slice and reaches
runtime.newobject with the original public key saved in its frame. -/
theorem Dispatched.request (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ w, AtRequest sig signature key v w := by
  have atCall := path.call
  have image := (DigestLayout.codeIn (a := btcdRV64OpcodeHash160Base)
    (bytes := btcdRV64OpcodeHash160) ok 35 rfl (by decide +kernel)).after atCall.kept
  have nip := DigestLayout.reloadIn (a := btcdRV64NipNBase) (code := btcdRV64NipN)
    ok 41 rfl (text 34 rfl (by decide +kernel))
  have jump := (DigestLayout.setupIn ok).1.jump
  have guard : readLE m (0x6000 + 16) 8 = 0x7000 := DigestLayout.guardIn ok
  have text := nip.after atCall.kept
  have stub := jump.after atCall.kept
  have room : (readLE v.mem (0x6000 + 16) 8).toNat < (hashBase old + 128).toNat := by
    rw [atCall.kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide)), guard]
    decide
  have update : DataAccess permissions.writable (window 0 + 288 + 8) 8 := by
    refine ⟨by decide, interval (by decide) ?_⟩
    intro x start stop
    exact .inr ⟨(show 0x4000000 ≤ (window 0 + 288 + 8).toNat by decide).trans start,
      stop.trans_le (by decide)⟩
  have safe : DisjointRead (hashBase old) 296 btcdRV64OpcodeHash160Base
      btcdRV64OpcodeHash160.size :=
    outside (by decide) (by decide) image.2.2.1 image.2.2.2
  have pop := hashPop (d := 2) (g := 0x6000) (sp := hashBase old)
    (main := window 2) (by decide) atCall.call image.1 image.2.1 safe
    text.1 text.2.1 (outside (by decide) (by decide) text.2.2.1 text.2.2.2)
    hashFrame.1 hashFrame.2 ⟨by decide, readable (by decide)⟩
    ⟨by decide, readable (by decide)⟩ (separate (by decide) (by decide) (by decide)) room
    ⟨by decide, readable (by decide)⟩ (readable (by decide)) (by decide) update
    (readable (by decide)) (by decide) (separateHash.field 288 24 (by decide))
    (separate (by decide) (by decide) (by decide)) atCall.header path.copy.1
  exact hashRequest image.1 image.2.1 safe stub.1 stub.2.1
    (outside (by decide) (by decide) stub.2.2.1 stub.2.2.2) hashFrame.1 hashFrame.2 pop

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
