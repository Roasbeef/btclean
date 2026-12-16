import BtcLean.Impl.ISA.X86.EngineWitnessSigningRequest

/-!
  # Ordinary digest buffer service

  Checked claims:
  * The explicit allocator contract accepts the actual type,
    guard and link, zeroes precisely the fresh array and permits a
    new independent choice of private stack scratch.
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

/-- A successful no-growth newobject response for the actual array
type, size and link. The service may use the private stack below SP. -/
def signingReply (scratch : Memory) (k : State) : Option State :=
  let n := readLE k.mem (k.regs 0) 8
  if k.pc = btcdAMD64NewObjectBase ∧ k.regs 4 = signingSP ∧
      readLE k.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 605 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < signingSP.toNat ∧
      k.regs 0 = btcdAMD64SingleTypeBase ∧ n = 32 ∧ readLE k.mem (k.regs 0 + 8) 8 = 0 then
    some (resume k singlePtr (LegacyBuffer.clear (clobber k.mem scratch signingSP) singlePtr n))
  else none

/-- The request receives a fresh, zeroed array through the explicit
runtime service. The reply supplies no hash computation. -/
structure SigningGrant (scratch : Memory) (k g : State) : Prop where
  /-- The guarded service takes the reached input. -/
  reply : signingReply scratch k = some g
  /-- The ABI resumes using the caller link and preserves previous objects. -/
  caller : Next.Resumes (bufferKeep signingSP singlePtr) k g
  /-- The only changes are private stack use and the zeroed result. -/
  mem : g.mem = LegacyBuffer.clear (clobber k.mem scratch signingSP) singlePtr 32
  /-- The instruction following the allocation call is next. -/
  pc : g.pc = btcdAMD64CalcSignatureHashBase + 605
  /-- AX returns the fresh array. -/
  result : g.regs 0 = singlePtr
  /-- The array is readable and writable and disjoint from the caller. -/
  fresh : Allocated permissions (bufferKeep signingSP singlePtr) signingSP singlePtr 32
  /-- Only the allocated size is cleared. -/
  zero : ∀ a : Nat, a < 32 → g.mem (singlePtr + word a) = 0
  /-- The scratch region is writable. -/
  stack : UserSpan permissions.writable 0x7000 (shaScratch signingSP)

/-- Every choice of private allocator stack gives the zeroed array
and resumes the real caller at its saved continuation. -/
theorem SigningRequest.grant {w : State} (req : SigningRequest w k) (scratch : Memory) :
    ∃ g, SigningGrant scratch k g := by
  have link : readLE k.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 605 := by
    rw [req.mem, readLE_store64]
  obtain ⟨sp, _, thread, _⟩ := req.caller
  have info := req.images.info
  refine ⟨resume k singlePtr (LegacyBuffer.clear (clobber k.mem scratch signingSP) singlePtr 32),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, (show readLE k.mem (k.regs 4) 8 = _ by rw [sp, link]), rfl, singleSpace.2,
    fun a ha => LegacyBuffer.clear_byte a ha, writable (by decide) (by decide)⟩
  · unfold signingReply
    dsimp only
    rw [req.typ, info.size]
    exact ite_eq_left ⟨req.pc, sp, link, thread, by rw [thread, req.guard]; decide,
      rfl, rfl, info.ptrs⟩
  intro addr alive
  have away : ¬ (addr - singlePtr).toNat < (32 : Word).toNat := by
    intro hit
    have here := singleSpace.2.1.2.2.2 (addr - singlePtr).toNat hit
    rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
    change ¬bufferKeep signingSP singlePtr (addr - singlePtr + singlePtr) at here
    rw [BitVec.sub_add_cancel] at here
    exact here alive
  simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
