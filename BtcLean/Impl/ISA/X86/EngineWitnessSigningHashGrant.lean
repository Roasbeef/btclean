import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashCall

/-!
  # The concrete digest record reply

  Checked claims:
  * A successful scoped newobject service uses the linked record
    type, size and measured continuation. Only its 120 bytes and
    independently chosen private stack scratch can change.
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

/-- The digest object begins beyond the caller's 32-byte result. -/
def hashPtr : Word := window 6 + 1280

/-- The entire 120-byte record is writable, readable and disjoint
from the result, the caller stack and all previous heap objects. -/
theorem hashSpace :
    singlePtr.toNat + 32 ≤ hashPtr.toNat ∧
    Allocated (hashAccess permissions) (bufferKeep driverSP hashPtr) driverSP hashPtr 120 :=
  ⟨by decide, ⟨by decide, readable (by decide),
    interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      ⟨hi.trans_le (by decide),
        .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- A successful no-growth newobject response for the actual record
type, size and link. The service may use the private stack below SP. -/
def hashReply (scratch : Memory) (k : State) : Option State :=
  let n := readLE k.mem (k.regs 0) 8
  if k.pc = btcdAMD64NewObjectBase ∧ k.regs 4 = driverSP ∧
      readLE k.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 54 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < driverSP.toNat ∧
      k.regs 0 = btcdAMD64ShaDigestTypeBase ∧ n = 120 ∧ readLE k.mem (k.regs 0 + 8) 8 = 0 then
    some (resume k hashPtr (LegacyBuffer.clear (clobber k.mem scratch driverSP) hashPtr n))
  else none

/-- The request receives a fresh, zeroed record through the explicit
runtime service. The reply supplies no hash computation. -/
structure HashGrant (scratch : Memory) (k g : State) : Prop where
  /-- The guarded service takes the reached input. -/
  reply : hashReply scratch k = some g
  /-- The ABI resumes using the caller link and preserves previous objects. -/
  caller : Next.Resumes (bufferKeep driverSP hashPtr) k g
  /-- The only changes are private stack use and the zeroed record. -/
  mem : g.mem = LegacyBuffer.clear (clobber k.mem scratch driverSP) hashPtr 120
  /-- The instruction following the allocation call is next. -/
  pc : g.pc = btcdAMD64DoubleHashRawBase + 54
  /-- AX returns the fresh record. -/
  result : g.regs 0 = hashPtr
  /-- The record is readable and writable and disjoint from the caller. -/
  fresh : Allocated (hashAccess permissions) (bufferKeep driverSP hashPtr) driverSP hashPtr 120
  /-- Only the allocated size is cleared. -/
  zero : ∀ a : Nat, a < 120 → g.mem (hashPtr + word a) = 0
  /-- The scratch region is writable. -/
  stack : UserSpan (hashAccess permissions).writable 0x7000 (shaScratch driverSP)

/-- Every choice of private allocator stack gives the zeroed record
and resumes the real caller at its saved continuation. -/
theorem HashRequest.grant (req : HashRequest x k) (scratch : Memory) :
    ∃ g, HashGrant scratch k g := by
  have link : readLE k.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 54 := by
    rw [req.mem]
    exact (driverStack_words _).1
  obtain ⟨sp, _, thread, _⟩ := req.caller
  have info := req.methods.info
  refine ⟨resume k hashPtr (LegacyBuffer.clear (clobber k.mem scratch driverSP) hashPtr 120),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, (show readLE k.mem (k.regs 4) 8 = _ by rw [sp, link]), rfl, hashSpace.2,
    fun a ha => LegacyBuffer.clear_byte a ha, writable (by decide) (by decide)⟩
  · unfold hashReply
    dsimp only
    rw [req.typ, info.size]
    exact ite_eq_left ⟨req.pc, sp, link, thread, by rw [thread, req.guard]; decide,
      rfl, rfl, info.ptrs⟩
  intro addr alive
  have away : ¬ (addr - hashPtr).toNat < (120 : Word).toNat := by
    intro hit
    have here := hashSpace.2.1.2.2.2 (addr - hashPtr).toNat hit
    rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
    change ¬bufferKeep driverSP hashPtr (addr - hashPtr + hashPtr) at here
    rw [BitVec.sub_add_cancel] at here
    exact here alive
  simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
