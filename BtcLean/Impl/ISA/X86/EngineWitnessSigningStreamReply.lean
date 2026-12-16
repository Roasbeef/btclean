import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamRequest

/-!
  # The scoped SHA writer reply

  Checked claims:
  * Each guarded request admits a full write and nil error
    using only the reached memory, method and slice.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


/-- The writer saves source, receiver and length in the stack
argument area. The nonempty-buffer path saves capacity as well. -/
def streamSpills (s : State) (m : Memory) : Memory :=
  let sp := s.regs 4
  let m₁ := storeLE 8 m (sp + 16) (s.regs 3)
  let m₂ := storeLE 8 (storeLE 8 m₁ (sp + 8) (s.regs 0)) (sp + 24) (s.regs 1)
  if readLE s.mem (s.regs 0 + 96) 8 = 0 then m₂ else storeLE 8 m₂ (sp + 32) (s.regs 7)

/-- The modeled writer consumes its actual input and prior stream.
The representative leaves inactive block bytes alone. Private
lower-stack contents can vary independently for each response. -/
def streamMemory (scratch : Memory) (s : State) : Memory :=
  let update := ShaStream.write s.mem (s.regs 0) (s.regs 3) (s.regs 1)
  clobber (streamSpills s update) scratch (s.regs 4)

/-- A successful writer returns the count and nil error interface
in AX, BX and CX. Other volatile registers are poisoned. -/
def streamResult (scratch : Memory) (s : State) : State :=
  let regs := fun j => match j with
    | 0 => s.regs 1
    | 3 | 1 => 0
    | 4 => s.regs 4 + 8
    | 5 | 14 | 46 | 47 => s.regs j
    | _ => 0xdead
  ⟨readLE s.mem (s.regs 4) 8, regs, .unknown, streamMemory scratch s, s.fsBase⟩

/-- The SHA-256 primitive is conditional on the measured entry,
return, receiver, guard, mode, pending count and slice widths.
The caller separately supplies permissions and stream validity. -/
def streamReply (link : Word) (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdAMD64ShaWriteBase ∧ readLE s.mem (s.regs 4) 8 = link ∧
      s.regs 14 = 0x6000 ∧ (readLE s.mem (s.regs 14 + 16) 8).toNat < (s.regs 4).toNat ∧
      s.regs 0 = hashPtr ∧ s.mem (s.regs 0 + 112) = 0 ∧
      (readLE s.mem (s.regs 0 + 96) 8).toNat < 64 ∧ (s.regs 1).toNat ≤ (s.regs 7).toNat ∧
      (readLE s.mem (s.regs 0 + 104) 8).toNat + (s.regs 1).toNat < 2 ^ 64 then
    some (streamResult scratch s)
  else none

/-- Every request satisfying the caller obligations has a modeled
response for every choice of private stack bytes. -/
theorem ShaWriteRequest.accept (req : ShaWriteRequest p link prior payload s) (scratch : Memory) :
    streamReply link scratch s = some (streamResult scratch s) := by
  have length := congrArg List.length req.argument
  simp only [ShaReply.argument, List.length_ofFn] at length
  refine ite_eq_left ⟨req.pc, req.saved, req.thread, ?_, req.receiver, req.input.variant, ?_,
    req.count, ?_⟩
  · rw [req.guard]
    exact Nat.lt_of_lt_of_le (by decide) req.room
  · have short := Sha256.pending_lt prior
    rw [req.input.used, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact short
  rw [req.input.total, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.input.bound, length]
  exact req.fits

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
