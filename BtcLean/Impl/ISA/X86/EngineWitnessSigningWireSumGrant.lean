import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSumReply

/-!
  # The x86-64 driver receives a fresh SHA-256 digest

  Checked claims:
  * Each independent scratch choice supplies a fresh 32-byte 32-capacity method result.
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

/-- All memory outside the exact digest span and the service stack
is protected when choosing the new result slice. -/
def sumKeep (a : Word) : Prop :=
  32 ≤ (a - sumPtr).toNat ∧ shaScratch driverSP ≤ (a - 0x7000).toNat

/-- The fresh result follows the method bytes. The earlier transaction
grants already include its readable and writable span. -/
theorem sumSpace (prev : permissions.Within p) :
    tagPtr.toNat + 4 ≤ sumPtr.toNat ∧ sumPtr.toNat + 32 ≤ TxCopy.inputTable.toNat ∧
    Allocated p sumKeep driverSP sumPtr 32 := by
  refine ⟨by decide, by decide, ⟨by decide, ?_, ?_⟩, ?_, by decide,
    separate (by decide) (by decide) (by decide)⟩
  · exact cloneRead prev (by decide)
  · refine ⟨by decide, ?_⟩
    intro j hj held
    have out := held.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at out
    omega
  refine interval (by decide) ?_
  intro a lo hi
  exact ⟨hi.trans_le (by decide), prev.2.2 a
    (.inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩)⟩

/-- The Sum response uses the current receiver with the actual link and
a fresh result outside every existing working object. -/
structure WireSumGrant (p : Permissions) (scratch : Memory) (prior : List UInt8)
    (s t : State) : Prop where
  /-- The driver made the measured request. -/
  req : WireSumRequest p prior s
  /-- The admitted service supplies the whole resulting state. -/
  reply : wireSumReply scratch s = some t
  /-- The fresh slice uses the pre-existing heap permissions. -/
  fresh : Allocated p sumKeep driverSP sumPtr 32
  /-- The digest lies between the tag and the first transaction grant. -/
  range : tagPtr.toNat + 4 ≤ sumPtr.toNat ∧ sumPtr.toNat + 32 ≤ TxCopy.inputTable.toNat
  /-- Only the private stack, argument slots and output may change. -/
  mem : t.mem = sumMemory scratch s
  /-- The actual result arrives at the second call site. -/
  pc : t.pc = btcdAMD64DoubleHashRawBase + 182
  /-- The original driver regains its stack and registers. -/
  caller : t.regs 4 = driverSP + 8 ∧ t.regs 5 = driverSP + 104 ∧
    t.regs 14 = 0x6000 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The FS base is unchanged. -/
  fs : t.fsBase = s.fsBase
  /-- The result slice contains the 32-byte digest. -/
  slice : t.regs 0 = sumPtr ∧ t.regs 3 = 32 ∧ t.regs 1 = 32

/-- Every choice of the private stack admits a response to the actual request. -/
theorem WireSumRequest.grant (req : WireSumRequest p prior s)
    (prev : permissions.Within p) (scratch : Memory) :
    ∃ t, WireSumGrant p scratch prior s t := by
  obtain ⟨lo, hi, alloc⟩ := sumSpace prev
  exact ⟨sumResult scratch s, req, req.accept scratch, alloc, ⟨lo, hi⟩, by rw [sumResult],
    req.link, ⟨congrArg (· + 8) req.caller.1, req.caller.2⟩, Eq.refl s.fsBase,
    Eq.refl sumPtr, Eq.refl (32 : Word), Eq.refl (32 : Word)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
