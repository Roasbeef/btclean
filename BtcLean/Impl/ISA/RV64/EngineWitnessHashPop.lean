import BtcLean.Impl.ISA.RV64.EngineWitnessHashMapped
import BtcLean.Impl.ISA.RV64.ExecuteHashSaved

/-!
  # The RV64 key-hash caller enters runtime.newobject

  At dispatch, the top slice points to the second unlocking
  payload. The handler saves the original data pointer, length and
  capacity returned by nipN before it reaches the allocation.

  Checked claims:
  * The concrete stack has room for both the handler and nipN.
  * The descriptor, continuation and returned slice are determined
    by checked instructions on the same memory as the dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {s w : State}

/-- The joint scratch region never touches the original engine. -/
theorem separateHash : DisjointRead (hashBase old) 296 (window 0) 440 :=
  separate (by decide) (by decide) (by decide)

/-- The handler and its nested nipN call have writable, aligned stack storage. -/
theorem hashFrame : Span permissions.writable (hashBase old) 296 ∧
    (hashBase old).toNat % 8 = 0 :=
  ⟨writable (by decide) (by decide), by decide⟩

/-- The reached stack and code admit the call to nipN and the subsequent
allocation with the actual duplicated key as its caller's saved slice. -/
theorem HashRunAt.request (run : HashRunAt m i sig h signature key s)
    (image : Loaded live old s.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size))
    (nip : Loaded live old m btcdRV64NipNBase btcdRV64NipN
      (TextAccess permissions btcdRV64NipNBase btcdRV64NipN.size))
    (jump : Loaded live old m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
      (TextAccess permissions btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size))
    (guard : readLE m (0x6000 + 16) 8 = 0x7000) :
    ∃ w, HashRequest permissions (hashBase old) (window 0) 0x6000
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
      (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode) 2 s w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, _, _, copy, _⟩ := run
  have text := nip.after atCall.kept
  have stub := jump.after atCall.kept
  have room : (readLE s.mem (0x6000 + 16) 8).toNat < (hashBase old + 128).toNat := by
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
    (separate (by decide) (by decide) (by decide)) atCall.header copy.1
  exact hashRequest image.1 image.2.1 safe stub.1 stub.2.1
    (outside (by decide) (by decide) stub.2.2.1 stub.2.2.2) hashFrame.1 hashFrame.2 pop

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
