import BtcLean.Impl.ISA.X86.EngineWitnessSingleRequest

/-!
  # The x86-64 allocator boundary for an exceptional SINGLE hash

  Checked claims:
  * The guarded ABI model accepts the mapped 32-byte array descriptor.
  * The returned array is zero everywhere, independently of private allocator scratch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The allocator uses the next aligned range beyond the deletion target. -/
def singlePtr : Word := window 6 + 1152

/-- The complete fresh range follows even a full 25-byte deletion target. -/
theorem singleSpace :
    deletedPtr.toNat + 25 ≤ singlePtr.toNat ∧
    Allocated permissions (bufferKeep signingSP singlePtr) signingSP singlePtr 32 :=
  ⟨by decide, ⟨by decide, readable (by decide),
    interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      ⟨hi.trans_le (by decide),
        .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- A successful no-growth newobject response for the actual array
type, size and link. The service may use the private stack below SP. -/
def singleReply (scratch : Memory) (k : State) : Option State :=
  let n := readLE k.mem (k.regs 0) 8
  if k.pc = btcdAMD64NewObjectBase ∧ k.regs 4 = signingSP ∧
      readLE k.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 87 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < signingSP.toNat ∧
      k.regs 0 = btcdAMD64SingleTypeBase ∧ n = 32 ∧ readLE k.mem (k.regs 0 + 8) 8 = 0 then
    some (resume k singlePtr (LegacyBuffer.clear (clobber k.mem scratch signingSP) singlePtr n))
  else none

/-- The request receives a fresh, zeroed array through the explicit
runtime service. No byte of the constant digest is supplied by hypothesis. -/
structure SingleGrant (scratch : Memory) (k g : State) : Prop where
  /-- The guarded service takes the reached input. -/
  reply : singleReply scratch k = some g
  /-- The ABI resumes using the caller link and preserves previous objects. -/
  caller : Next.Resumes (bufferKeep signingSP singlePtr) k g
  /-- The instruction following the allocation call is next. -/
  pc : g.pc = btcdAMD64CalcSignatureHashBase + 87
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
theorem SingleRequest.grant (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i h bytes method j t u) (scratch : Memory) :
    ∃ g, SingleGrant scratch k g := by
  have guard := ((cut.kept.trans (singleKeep req.mem)) _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.guard
  have link : readLE k.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 87 := by
    rw [req.mem, readLE_store64]
  obtain ⟨sp, _, thread, _⟩ := req.caller
  have info := req.images.info
  refine ⟨resume k singlePtr (LegacyBuffer.clear (clobber k.mem scratch signingSP) singlePtr 32),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    (show readLE k.mem (k.regs 4) 8 = _ by rw [sp, link]), rfl, singleSpace.2,
    fun a ha => LegacyBuffer.clear_byte a ha, writable (by decide) (by decide)⟩
  · unfold singleReply
    dsimp only
    rw [req.typ, info.size]
    exact ite_eq_left ⟨req.pc, sp, link, thread, by rw [thread, guard]; decide,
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
