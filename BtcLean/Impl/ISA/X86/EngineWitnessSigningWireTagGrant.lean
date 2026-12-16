import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagRequest

/-!
  # The fresh x86-64 signing suffix

  Checked claims:
  * The linked byte allocation requires non-growing stack and four measured bytes.
  * Every lower scratch choice supports the same ABI response and fresh object.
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

variable {sp : Word} {origin : Memory}

/-- The method allocation follows the returned channel buffer. -/
def tagPtr : Word := window 6 + 1728

/-- All memory outside private scratch and the four new bytes is protected. -/
def tagKeep (a : Word) : Prop :=
  4 ≤ (a - tagPtr).toNat ∧ shaScratch (tagSP - 8) ≤ (a - 0x7000).toNat

/-- The exact new bytes lie after the earlier serializer buffer and
before all four copied vectors. The original permissions already cover them. -/
theorem tagSpace (prev : permissions.Within p) :
    buffer.toNat + 8 ≤ tagPtr.toNat ∧ tagPtr.toNat + 4 ≤ TxCopy.inputTable.toNat ∧
    Allocated p tagKeep (tagSP - 8) tagPtr 4 := by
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

/-- The no-growth service checks the pushed link, byte descriptor
and both measured bounds before returning a zeroed allocation. -/
def tagReply (scratch : Memory) (k : State) : Option State :=
  if k.pc = btcdAMD64MakeSliceBase ∧ k.regs 4 = tagSP - 8 ∧
      readLE k.mem (k.regs 4) 8 = btcdAMD64BinaryWriteBase + 124 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < (k.regs 4).toNat ∧
      k.regs 0 = btcdAMD64ByteTypeBase ∧ readLE k.mem (k.regs 0) 8 = 1 ∧
      readLE k.mem (k.regs 0 + 8) 8 = 0 ∧ k.regs 3 = 4 ∧ k.regs 1 = 4 then
    some (resume k tagPtr (LegacyBuffer.clear (clobber k.mem scratch (tagSP - 8)) tagPtr
      (k.regs 1)))
  else none

/-- The successful grant returns the four-byte area under the
same live permissions and the measured allocator entry. -/
structure TagGrant (p : Permissions) (scratch : Memory) (k b : State) : Prop where
  /-- The requested allocator is installed and executable. -/
  code : Loaded live old k.mem btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan p.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)
  /-- The descriptor, link and guard are accessible on entry. -/
  reads : UserSpan p.readable (k.regs 0) 16 ∧ UserSpan p.readable (k.regs 4) 8 ∧
    UserSpan p.readable (k.regs 14 + 16) 8
  /-- The callee can write its private stack area. -/
  write : UserSpan p.writable 0x7000 (shaScratch (tagSP - 8))
  /-- The reply is conditional on the original checked arguments. -/
  reply : tagReply scratch k = some b
  /-- The ABI and every byte outside the two affected intervals survive. -/
  caller : Next.Resumes tagKeep k b
  /-- All modified bytes are accounted for by these two memory operations. -/
  mem : b.mem = LegacyBuffer.clear (clobber k.mem scratch (tagSP - 8)) tagPtr 4
  /-- The allocator resumes the measured call. -/
  pc : b.pc = btcdAMD64BinaryWriteBase + 124
  /-- The returned pointer is the new object. -/
  result : b.regs 0 = tagPtr
  /-- The allocated region is disjoint and has the requested bounds. -/
  fresh : Allocated p tagKeep (tagSP - 8) tagPtr 4
  /-- All four bytes start at zero. -/
  zero : ∀ j : Nat, j < 4 → b.mem (tagPtr + word j) = 0

/-- Every lower-stack choice admits the requested fresh grant.
The byte size and pointer prefix come from the actual descriptor. -/
theorem TagRequest.grant (req : TagRequest origin method prior k) (prev : permissions.Within p)
    (scratch : Memory) : ∃ b, TagGrant p scratch k b := by
  obtain ⟨sp, _, gor, _⟩ := req.caller
  obtain ⟨typ, len, cap⟩ := req.args
  have info := req.data.code.info
  obtain ⟨mapped, ex, span⟩ := req.data.code.allocator
  refine ⟨resume k tagPtr (LegacyBuffer.clear (clobber k.mem scratch (tagSP - 8)) tagPtr 4),
    ⟨mapped, ex.mono (fun a h => ⟨h.1, prev.1 a h.2⟩), span⟩,
    ⟨by rw [typ]; exact cloneRead prev (by decide), by rw [sp]; exact cloneRead prev (by decide),
      by rw [gor]; exact cloneRead prev (by decide)⟩,
    wireWritable prev (by decide) (by decide), ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, req.link, rfl, (tagSpace prev).2.2,
    fun j hj => LegacyBuffer.clear_byte j hj⟩
  · unfold tagReply
    rw [cap]
    exact ite_eq_left ⟨req.pc, sp, req.link, gor, by rw [gor, sp, req.data.ready.guard]; decide,
      typ, by rw [typ, info.byteSize], by rw [typ, info.bytePtrs], len, rfl⟩
  intro addr alive
  have away : ¬ (addr - tagPtr).toNat < (4 : Word).toNat := Nat.not_lt.mpr alive.1
  simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
