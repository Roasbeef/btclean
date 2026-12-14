import BtcLean.Impl.ISA.RV64.EngineWitnessDigestStart
import BtcLean.Impl.ISA.Digest

/-!
  # The RV64 btcd allocation for the Hash160 result

  Model one reached newobject call with a deterministic response
  in window four. The first four windows hold the
  engine, the script pair and the two stack arrays. Window five
  holds the earlier conversion result.

  Checked claims:
  * The argument identifies the pinned [20]byte descriptor.
  * The reply provides a fresh aligned zeroed object, preserves
    the previous live bytes and returns to the recorded link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {s w : State}

/-- A digest allocation touches exactly the twenty-byte destination range. -/
def zeroDigest (m : Memory) : Memory :=
  fun x => if (x - window 4).toNat < 20 then 0 else m x

/-- This runtime edge recognizes only the requested type and reached hash link. -/
def digestReply (s : State) : Option State :=
  if s.pc = btcdRV64NewObjectBase ∧ s.regs 1 = btcdRV64OpcodeHash160Base + 82 ∧
      s.regs 10 = btcdRV64DigestTypeBase then
    some (resume s (window 4) (zeroDigest s.mem))
  else none

/-- The fifth window is fresh relative to the four live objects and the caller. -/
theorem digestSpace : Allocated permissions (prior 4) (hashBase old + 136) (window 4) 20 := by
  have lower : Before (prior 4) 4 := fun _ bound => bound
  have fresh := lower.allocate (n := 20) (by decide) (by decide)
  exact ⟨fresh.1, fresh.2.1, fresh.2.2.1, separate (by decide) (by decide) (by decide)⟩

/-- Every byte of the assigned object is initially zero. -/
theorem zeroDigest_at (m : Memory) (j : Nat) (hj : j < 20) :
    zeroDigest m (window 4 + word j) = 0 := by
  unfold zeroDigest
  apply ite_eq_left
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- No other memory byte is changed by the allocation. -/
theorem zeroDigest_outside (m : Memory) :
    Keeps (fun x => 20 ≤ (x - window 4).toNat) m (zeroDigest m) :=
  fun _ h => ite_eq_right (Nat.not_lt_of_le h)

/-- The reply preserves the caller and all objects below the digest window. -/
theorem digestResumes (s : State) :
    Next.Resumes (prior 4) s (resume s (window 4) (zeroDigest s.mem)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro x hx
  apply ite_eq_right
  intro hit
  have outside := digestSpace.1.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside hx

/-- The allocator respects the ordinary typed call contract at the reached hash link. -/
theorem digestRuntime (start : State) :
    ObjectRuntime permissions (prior 4) digestReply start (hashBase old + 136) 0x6000
      (btcdRV64OpcodeHash160Base + 82) btcdRV64DigestTypeBase btcdRV64DigestType 20 := by
  intro s _ call
  refine ⟨_, ?_, digestResumes s, digestSpace⟩
  exact ite_eq_left (by exact ⟨call.1, call.2.1, call.2.2.2.2.1⟩)

/-- The request's type pointer, the observed Go layout and the reached
allocator entry agree on a 20-byte allocation. -/
theorem AtRequest.typed (req : AtRequest sig signature key s w)
    (callee : Loaded live old w.mem btcdRV64NewObjectBase btcdRV64NewObject
      (TextAccess permissions btcdRV64NewObjectBase btcdRV64NewObject.size))
    (typ : Loaded live old w.mem btcdRV64DigestTypeBase btcdRV64DigestType
      (Span permissions.readable btcdRV64DigestTypeBase btcdRV64DigestType.size))
    (byte : Mapped btcdRV64ByteTypeBase btcdRV64ByteType w.mem) :
    ObjectCall permissions (hashBase old + 136) 0x6000 (btcdRV64OpcodeHash160Base + 82)
      btcdRV64DigestTypeBase btcdRV64DigestType 20 w ∧
    DigestInfo w.mem btcdRV64DigestTypeBase btcdRV64ByteTypeBase := by
  have info := DigestInfo.rv64 typ.1 byte
  have arg : w.regs 10 = btcdRV64DigestTypeBase := req.descriptor
  exact ⟨⟨req.pc, req.link, req.stack, req.thread, arg, callee.1, callee.2.1, typ.1,
    typ.2.1, by rw [arg, info.size]; rfl⟩, info⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
