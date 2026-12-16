import BtcLean.Impl.ISA.RV64.EngineWitnessSigningRequest

/-!
  # A fresh result array on the ordinary signing path

  The two signing branches are exclusive, so they use the same
  fresh 32-byte result address. The ordinary branch also has four
  allocated tables above that address. Their preservation follows
  separately from the exact memory effect.

  Checked claims:
  * The guarded no-growth allocator resumes the actual continuation.
  * All 32 bytes start zero and the private stack bytes are arbitrary.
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

variable {w : State}

/-- A normal no-growth response uses the actual array size and pointer
prefix at the reached call. It supplies no serialized bytes or hash. -/
def signingReply (scratch : Memory) (a : State) : Option State :=
  let n := readLE a.mem (a.regs 10) 8
  if a.pc = btcdRV64NewObjectBase ∧ a.regs 1 = btcdRV64CalcSignatureHashBase + 472 ∧
      a.regs 2 = signingSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = btcdRV64SingleTypeBase ∧ n = 32 ∧ readLE a.mem (a.regs 10 + 8) 8 = 0 then
    some (resume a singlePtr (bufferHeap signingSP singlePtr n scratch a.mem))
  else none

/-- The allocation clears a fresh 32-byte region without moving the stack. -/
structure SigningGrant (scratch : Memory) (a b : State) : Prop where
  /-- The explicit service responds to this request. -/
  reply : signingReply scratch a = some b
  /-- The caller resumes with its stack and thread. -/
  caller : Next.Resumes (bufferLive signingSP singlePtr) a b
  /-- The only possible changes are private stack and fresh array bytes. -/
  mem : b.mem = bufferHeap signingSP singlePtr 32 scratch a.mem
  /-- The returned word is the actual fresh address. -/
  ptr : b.regs 10 = singlePtr
  /-- The result lies beyond the deletion buffer and before all four copy buffers. -/
  extent : deletionPtr.toNat + 25 ≤ singlePtr.toNat ∧ singlePtr.toNat + 32 ≤ 0x4070000
  /-- The array is accessible and disjoint from the caller. -/
  fresh : Allocated permissions (bufferLive signingSP singlePtr) signingSP singlePtr 32
  /-- Every byte of the result starts zero. -/
  clear : ∀ i, i < 32 → b.mem (singlePtr + word i) = 0
  /-- The private scratch region is writable. -/
  stack : Span permissions.writable 0x7000 (signingSP.toNat - 0x7000)

/-- Each independent private stack choice produces a fresh zero array
when the ordinary signing caller reaches the typed allocation. -/
theorem SigningRequest.grant (ask : SigningRequest w a) (scratch : Memory) :
    ∃ b, SigningGrant scratch a b := by
  have space : Allocated permissions (bufferLive signingSP singlePtr) signingSP singlePtr 32 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume a singlePtr (bufferHeap signingSP singlePtr 32 scratch a.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ space⟩, rfl, rfl, by decide, space,
    ?_, writable (by decide) (by decide)⟩
  case refine_2 =>
    intro i hi
    change bufferHeap signingSP singlePtr 32 scratch a.mem _ = 0
    exact LegacyBuffer.clear_byte i hi
  obtain ⟨pc, link, sp, g, arg, _⟩ := ask.call
  unfold signingReply
  dsimp only
  rw [arg, ask.typed.size]
  exact ite_eq_left ⟨pc, link, sp, g, by rw [sp, g, ask.guard]; decide, rfl, rfl,
    ask.typed.ptrs⟩

/-- The ordinary reply leaves every protected code image and all
original caller data outside the private frame intact. -/
theorem SigningGrant.kept (grant : SigningGrant scratch a b) :
    Core.Heap.Preserved live old 296 a.mem b.mem := by
  intro x n span gap
  exact grant.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
