import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashCall

/-!
  # The independent digest state allocation

  Checked claims:
  * The guarded allocator supplies only a fresh, zeroed digest record.
  * The arbitrary lower stack stops below the new saved link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

/-- The digest state is separate from the 32-byte output. -/
def hashPtr : Word := window 6 + 1280

/-- A normal no-growth response uses the actual record size and pointer
prefix at the reached call. It supplies no serialized bytes or hash. -/
def hashReply (scratch : Memory) (a : State) : Option State :=
  let n := readLE a.mem (a.regs 10) 8
  if a.pc = btcdRV64NewObjectBase ∧ a.regs 1 = btcdRV64DoubleHashRawBase + 94 ∧
      a.regs 2 = driverSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = btcdRV64ShaDigestTypeBase ∧ n = 120 ∧ readLE a.mem (a.regs 10 + 8) 8 = 0 then
    some (resume a hashPtr (bufferHeap driverSP hashPtr n scratch a.mem))
  else none

/-- The allocation clears a fresh 120-byte region without moving the stack. -/
structure HashGrant (scratch : Memory) (a b : State) : Prop where
  /-- The explicit service responds to this request. -/
  reply : hashReply scratch a = some b
  /-- The caller resumes with its stack and thread. -/
  caller : Next.Resumes (bufferLive driverSP hashPtr) a b
  /-- The only possible changes are private stack and fresh record bytes. -/
  mem : b.mem = bufferHeap driverSP hashPtr 120 scratch a.mem
  /-- The returned word is the actual fresh address. -/
  ptr : b.regs 10 = hashPtr
  /-- The result lies beyond the hash result and before all four copy buffers. -/
  extent : singlePtr.toNat + 32 ≤ hashPtr.toNat ∧ hashPtr.toNat + 120 ≤ 0x4070000
  /-- The record is accessible and disjoint from the caller. -/
  fresh : Allocated permissions (bufferLive driverSP hashPtr) driverSP hashPtr 120
  /-- Every byte of the result starts zero. -/
  clear : ∀ i, i < 120 → b.mem (hashPtr + word i) = 0
  /-- The private scratch region is writable. -/
  stack : Span permissions.writable 0x7000 (driverSP.toNat - 0x7000)

/-- Each independent private stack choice produces a fresh zero record
when the hash driver reaches the typed allocation. -/
theorem HashRequest.grant (ask : HashRequest w a) (scratch : Memory) :
    ∃ b, HashGrant scratch a b := by
  have space : Allocated permissions (bufferLive driverSP hashPtr) driverSP hashPtr 120 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume a hashPtr (bufferHeap driverSP hashPtr 120 scratch a.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ space⟩, rfl, rfl, by decide, space,
    ?_, writable (by decide) (by decide)⟩
  case refine_2 =>
    intro i hi
    change bufferHeap driverSP hashPtr 120 scratch a.mem _ = 0
    exact LegacyBuffer.clear_byte i hi
  obtain ⟨pc, link, sp, g, arg, _⟩ := ask.call
  unfold hashReply
  dsimp only
  rw [arg, ask.methods.info.size]
  exact ite_eq_left ⟨pc, link, sp, g, by rw [sp, g, ask.guard]; decide, rfl, rfl,
    ask.methods.info.ptrs⟩

/-- The ordinary reply leaves every protected code image and all
original caller data outside the private frame intact. -/
theorem HashGrant.kept (grant : HashGrant scratch a b) :
    Core.Heap.Preserved live old 296 a.mem b.mem := by
  intro x n span gap
  exact grant.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
