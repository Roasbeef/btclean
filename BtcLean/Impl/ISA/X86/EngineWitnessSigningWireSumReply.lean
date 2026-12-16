import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSumCall

/-!
  # The x86-64 empty-prefix SHA Sum service

  Checked claims:
  * The digest is computed from the measured receiver, with four argument spills.
  * The checked caller permits every choice of private stack contents.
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

variable {sp : Word}

/-- The service chooses a fresh 32-byte slice after the signing word. -/
def sumPtr : Word := window 6 + 1792

/-- The receiver and three nil prefix words occupy the incoming argument slots. -/
def sumSpills (s : State) (m : Memory) : Memory :=
  let sp := s.regs 4
  let first := storeLE 8 m (sp + 8) (s.regs 0)
  let second := storeLE 8 first (sp + 24) (s.regs 1)
  storeLE 8 (storeLE 8 second (sp + 16) (s.regs 3)) (sp + 32) (s.regs 7)

/-- Sum finalizes the actual SHA state. Its four spills and all
private bytes below the link may change. -/
def sumMemory (scratch : Memory) (s : State) : Memory :=
  clobber (sumSpills s (ShaStream.sum s.mem (s.regs 0) sumPtr)) scratch (s.regs 4)

/-- The returned digest has capacity 32. Unused volatile registers
are poisoned and the actual link is popped. -/
def sumResult (scratch : Memory) (s : State) : State :=
  let regs := fun j => match j with
    | 0 => sumPtr
    | 3 | 1 => 32
    | 4 => s.regs 4 + 8
    | 5 | 14 | 46 | 47 => s.regs j
    | _ => 0xdead
  ⟨readLE s.mem (s.regs 4) 8, regs, .unknown, sumMemory scratch s, s.fsBase⟩

/-- The scoped primitive accepts the measured +182 call with nil prefix,
an ordinary SHA-256 receiver and enough room for the regular frame. -/
def wireSumReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdAMD64ShaSumBase ∧ readLE s.mem (s.regs 4) 8 = btcdAMD64DoubleHashRawBase + 182 ∧
      s.regs 4 = driverSP ∧ s.regs 14 = 0x6000 ∧
      (readLE s.mem (s.regs 14 + 16) 8).toNat < (s.regs 4 - 96).toNat ∧
      s.regs 0 = hashPtr ∧ s.mem (s.regs 0 + 112) = 0 ∧
      (readLE s.mem (s.regs 0 + 96) 8).toNat < 64 ∧
      s.regs 3 = 0 ∧ s.regs 1 = 0 ∧ s.regs 7 = 0 then
    some (sumResult scratch s)
  else none

/-- Each actual submission satisfies the service guard under any lower scratch. -/
theorem WireSumRequest.accept (req : WireSumRequest p prior s) (scratch : Memory) :
    wireSumReply scratch s = some (sumResult scratch s) := by
  refine ite_eq_left ⟨req.pc, req.link, req.caller.1, req.caller.2.2.1, req.room.1,
    req.ptr, req.stream.variant, ?_, req.empty⟩
  have short := Sha256.pending_lt prior
  rw [req.stream.used, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact short

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
