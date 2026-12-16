import BtcLean.Impl.ISA.RV64.VerifySequencePoolLayout
import BtcLean.Impl.ISA.RV64.VerifyPairExampleAllocate
import BtcLean.Impl.ISA.Spend.SignatureCapacity

/-!
  # A sequence allocator and library service for RV64 Core

  The reader's request size selects its pool slot. A fresh array
  records the original depth in a private word. The two payload
  allocation sites consume that depth and advance it by one.
  The guest cannot read or change this metadata. Sized delete
  returns without writing to the retired allocation. The signature
  builder has a separate malloc region for its single growth call.
  The checker may reuse that region after the builder releases it.

  Checked claims:
  * The private depth survives every checked client instruction.
  * Allocation responses preserve every required register and
    cannot change any byte in the reserved live ranges.
  * Both the 32-byte verifier fill and the 19-byte tail fill
    have concrete memory effects, as does the bulk move.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open SequencePool

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate fill)
open VerifyPairExample (allocated)

/-- The depth word is immediately beyond the entire user heap. -/
def tag : Word := 0x90000000

/-- The private word records the number of payload slots already used. -/
def index (m : Memory) : Nat := (readLE m tag 8).toNat

/-- The guest can neither read nor write the metadata. -/
theorem privateTag :
    Span (fun x => ¬permissions.readable x ∧ ¬permissions.writable x) tag 8 := by
  apply EngineWitness.interval (by decide)
  intro x lo hi
  change 0x90000000 ≤ x.toNat at lo
  simp only [permissions]
  omega

/-- A checked trace cannot modify the private allocator index. -/
theorem unchanged {s t : State} (path : CheckedTrace permissions s t) :
    index t.mem = index s.mem := by
  have keep : Tokenizer.Keeps (fun x => ¬permissions.writable x) s.mem t.mem :=
    fun _ h => path.frame h
  exact congrArg BitVec.toNat (keep.read (privateTag.mono fun _ h => h.2))

/-- Publish one pointer and update only the private word. -/
def give (s : State) (ptr : Word) (d : Nat) : State :=
  { allocate s ptr with mem := store64 s.mem tag (word d) }

/-- A bounded index is recorded without truncation. -/
theorem given (s : State) (ptr : Word) {d : Nat} (bound : d ≤ 1001) :
    index (give s ptr d).mem = d := by
  change (readLE (store64 s.mem tag (word d)) tag 8).toNat = d
  rw [readLE_store64, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Updating the private index preserves every client live byte and
all callee-saved registers. -/
theorem given_abi {live : Word → Prop} {d : Nat} (h : Reserved d live)
    (small : d ≤ 1000) (s : State) (ptr : Word) (next : Nat) :
    GetOp.Resumes live s (give s ptr next) := by
  refine ⟨rfl, (allocated live s ptr).2.1, ?_⟩
  intro x held
  have away : ¬(x - tag).toNat < 8 :=
    fun near => h.privateByte small (SequencePool.region (by decide) near).1 held
  exact ite_eq_right away

/-- The allocation link selects the reader, array or payload service.
OP_DUP reuses the reader pool after the first reader is released.
OP_HASH160 reuses it after OP_DUP releases its temporary. A one-entry
array resets the index to zero. At the P2PKH copy site, the
third payload slot is free after deleting the duplicate. The Boolean
copy can reuse the same slot once the digest has been released.
CHECKSIG can reuse it again after the comparison result is consumed. -/
def allocation (s : State) : Option State :=
  let n := (s.regs 10).toNat
  if s.regs 1 = coreRV64GetOpBase + 318 ∨
      s.regs 1 = coreRV64EvalScriptBase + 4672 ∨
      s.regs 1 = coreRV64EvalScriptBase + 1714 then
    some (allocate s (reader n))
  else if s.regs 1 = coreRV64StackCopyBase + 446 then
    some (give s (headers (n / 24)) (n / 48))
  else if s.regs 1 = coreRV64StackCopyBase + 152 ∨
      s.regs 1 = coreRV64EvalScriptBase + 1214 then
    some (give s (payload (index s.mem)) (index s.mem + 1))
  else if (s.regs 1 = coreRV64EvalScriptBase + 1912 ∧ s.regs 10 = 20) ∨
      (s.regs 1 = coreRV64EvalScriptBase + 6354 ∧ s.regs 10 = 1) ∨
      (s.regs 1 = coreRV64EvalScriptBase + 7526 ∧ s.regs 10 = 1) then
    some (allocate s (payload 2))
  else if s.regs 1 = coreRV64CheckECDSASignatureBase + 224 ∧ 1 ≤ n ∧ n ≤ 520 then
    some (allocate s signatureBuffer)
  else none

/-- Copy the requested bytes from the source snapshot into the destination. -/
def move (s : State) : State :=
  ⟨s.regs 1, s.regs, fun a =>
    let off := a - s.regs 10
    if off.toNat < (s.regs 12).toNat then s.mem (s.regs 11 + off) else s.mem a⟩

/-- The linked allocation and sized-delete entries share a service
with the resolved fill, move, signature growth, header copy, signature release,
checker key copy, missing-output digest copy and two DER scalar copies. -/
def respond (s : State) : Option State :=
  if s.pc = 0x5300 then some (move s)
  else if s.pc = fill ∧ s.regs 11 = 0 ∧ (s.regs 12 = 32 ∨ s.regs 12 = 19) then
    some ⟨s.regs 1, s.regs, storeLE (s.regs 12).toNat s.mem (s.regs 10) 0⟩
  else if s.pc = coreRV64OperatorNewBase then allocation s
  else if s.pc = coreRV64SizedDeleteBase then some ⟨s.regs 1, s.regs, s.mem⟩
  else if s.pc = 0x5500 ∧ s.regs 1 = coreRV64PrevectorChangeBase + 112 ∧
      43 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 784 then
    some (allocate s signatureBuffer)
  else if s.pc = 0x5700 ∧ s.regs 1 = coreRV64PrevectorChangeBase + 134 ∧
      s.regs 10 = signatureBuffer ∧ 1 ≤ (s.regs 12).toNat ∧ (s.regs 12).toNat ≤ 3 then
    some (move s)
  else if s.pc = 0x5600 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 604 ∧
      s.regs 10 = signatureBuffer then
    some ⟨s.regs 1, s.regs, s.mem⟩
  else if s.pc = 0x5700 ∧ s.regs 1 = coreRV64CheckECDSASignatureBase + 162 ∧
      s.regs 10 = s.regs 2 + 64 ∧ (s.regs 12 = 33 ∨ s.regs 12 = 65) then
    some (move s)
  else if s.pc = 0x5700 ∧ s.regs 1 = coreRV64SignatureHashBase + 1298 ∧
      s.regs 10 = s.regs 2 + 864 ∧ s.regs 11 = coreRV64LegacyOneBase ∧ s.regs 12 = 32 then
    some (move s)
  else if s.pc = 0x5700 ∧ s.regs 1 = coreRV64ParseDerLaxBase + 316 ∧
      s.regs 10 = s.regs 2 + 8 ∧ s.regs 11 = signatureBuffer + 4 ∧ s.regs 12 = 32 then
    some (move s)
  else if s.pc = 0x5700 ∧ s.regs 1 = coreRV64ParseDerLaxBase + 550 ∧
      s.regs 10 = s.regs 2 + 40 ∧ s.regs 11 = signatureBuffer + 38 ∧ s.regs 12 = 32 then
    some (move s)
  else none

/-- Operator new reaches the allocator at the exact linked entry. -/
theorem atNew {s : State} (pc : s.pc = coreRV64OperatorNewBase) :
    respond s = allocation s := by
  rw [respond, pc, ite_eq_right (by decide), ite_eq_right (fun h =>
    (by decide : coreRV64OperatorNewBase ≠ fill) h.1), ite_eq_left rfl]

/-- The linked hash allocation returns a 20-byte reader slot
at the actual handler link. -/
theorem hashReply {s : State} (pc : s.pc = coreRV64OperatorNewBase)
    (ra : s.regs 1 = coreRV64EvalScriptBase + 1714) (arg : s.regs 10 = 20) :
    respond s = some (VerifyWitness.allocate s (reader 20)) := by
  rw [atNew pc, allocation, ra, arg]
  rfl

/-- The delete service preserves the entire memory and returns to x1. -/
theorem atDelete {s : State} (pc : s.pc = coreRV64SizedDeleteBase) :
    respond s = some ⟨s.regs 1, s.regs, s.mem⟩ := by
  rw [respond, pc, ite_eq_right (by decide), ite_eq_right (fun h =>
    (by decide : coreRV64SizedDeleteBase ≠ fill) h.1), ite_eq_right (by decide), ite_eq_left rfl]

/-- The fill service stores 32 zero bytes and returns to the caller. -/
theorem fills : Memset.Runtime permissions fill respond := by
  intro s req
  obtain ⟨pc, _, _, zero, size, _⟩ := req
  refine ⟨⟨s.regs 1, s.regs, storeLE 32 s.mem (s.regs 10) 0⟩, ?_, rfl, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [respond, pc, ite_eq_right (by decide), ite_eq_left ⟨rfl, zero, Or.inl size⟩, size]
  rfl

/-- At the resolved fill entry, a 19-byte zero request writes
exactly that range from the destination in x10 and returns to x1. -/
theorem fillTail {s : State} (pc : s.pc = fill) (zero : s.regs 11 = 0) (size : s.regs 12 = 19) :
    respond s = some ⟨s.regs 1, s.regs, storeLE 19 s.mem (s.regs 10) 0⟩ := by
  rw [respond, pc, ite_eq_right (by decide), ite_eq_left ⟨rfl, zero, Or.inr size⟩, size]
  rfl

/-- Bulk copies work for every valid service request, including any
of the live sets used during array growth and spare insertion. -/
theorem moves (live : Word → Prop) : Memmove.Runtime permissions live 0x5300 respond := by
  rintro n s ⟨pc, _, _, _, _, bound, arg, _, _, _, free⟩
  have size : (s.regs 12).toNat = n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [respond, ite_eq_left pc]
  refine ⟨_, rfl, ⟨rfl, fun _ _ => rfl, ?_⟩, rfl, ?_⟩
  · intro a held
    dsimp only [move]
    rw [size]
    split
    · rename_i hit
      have gap := free.2 (a - s.regs 10).toNat hit
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at gap
      exact (gap held).elim
    rfl
  intro i hi
  dsimp only [move]
  rw [BitVec.add_comm (s.regs 10), BitVec.add_sub_cancel, size, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), ite_eq_left hi]

end BtcLean.Impl.ISA.RV64.VerifySequencePool
