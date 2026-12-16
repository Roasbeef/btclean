import BtcLean.Impl.ISA.ShaStreamSum
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSumCall

/-!
  # The empty-prefix RV64 SHA Sum response

  Checked claims:
  * Finalization reads the incoming digest and writes only the fresh output slice.
  * A reached request passes the empty-prefix, stack, count and variant tests.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The 32-byte output starts above the last four-byte writer scratch. -/
def sumPtr : Word := window 6 + 1792

/-- The method saves its receiver and empty slice in its incoming argument slots. -/
def sumSpills (s : State) (m : Memory) : Memory :=
  let sp := s.regs 2
  let a := storeLE 8 m (sp + 8) (s.regs 10)
  let b := storeLE 8 a (sp + 24) (s.regs 12)
  storeLE 8 (storeLE 8 b (sp + 16) (s.regs 11)) (sp + 32) (s.regs 13)

/-- The loaded SHA state determines the fresh digest, independently of
all lower private stack bytes and the four argument spills. -/
def sumMemory (scratch : Memory) (s : State) : Memory :=
  streamPrivate (s.regs 2) scratch (sumSpills s (ShaStream.sum s.mem (s.regs 10) sumPtr))

/-- An empty prefix produces the 32-byte slice. The chosen allocation
has capacity 32. The service preserves the caller stack and thread. -/
def sumResult (scratch : Memory) (s : State) : State :=
  let regs := fun j => match j with
    | 0 => 0
    | 2 | 3 | 4 | 27 => s.regs j
    | 10 => sumPtr
    | 11 | 12 => 32
    | _ => 0xdead
  ⟨s.regs 1, regs, sumMemory scratch s⟩

/-- This scoped SHA service permits only the actual driver call on
the regular SHA-256 variant with an empty slice and no stack growth. -/
def wireSumReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdRV64ShaSumBase ∧ s.regs 1 = btcdRV64DoubleHashRawBase + 188 ∧
      s.regs 2 = driverSP ∧ s.regs 27 = 0x6000 ∧
      (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2 + -96).toNat ∧
      s.regs 10 = hashPtr ∧ s.mem (s.regs 10 + 112) = 0 ∧
      (readLE s.mem (s.regs 10 + 96) 8).toNat < 64 ∧
      s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ s.regs 13 = 0 then
    some (sumResult scratch s)
  else none

/-- The actual request and preserved receiver satisfy every guard. -/
theorem WireSumRequest.accept (req : WireSumRequest baseMem prior s) (scratch : Memory) :
    wireSumReply scratch s = some (sumResult scratch s) := by
  refine ite_eq_left ⟨req.pc, req.link, req.caller.1, req.caller.2, req.room.1, req.ptr,
    by rw [req.ptr]; exact req.ready.stream.variant, ?_, req.empty⟩
  have short := Sha256.pending_lt prior
  rw [req.ptr, req.ready.stream.used, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact short

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
