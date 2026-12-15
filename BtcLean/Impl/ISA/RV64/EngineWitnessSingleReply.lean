import BtcLean.Impl.ISA.RV64.EngineWitnessSingleRequest

/-!
  # A fresh RV64 result for the exceptional signing branch

  Checked claims:
  * The service reads the requested size from its actual type argument.
  * The zeroed result follows both signature removal buffers. Arbitrary
    private stack contents leave the caller's link intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 32768

variable {i : Nat} {sig h bytes : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v : State} {offset : Word}

variable {a b : State} {scratch : Memory}

/-- The next aligned address follows the complete deletion buffer. -/
def singlePtr : Word := window 6 + 1152

/-- This no-growth allocation uses the actual type size and pointer
prefix. Only the reached missing-output call is serviced. -/
def singleReply (scratch : Memory) (a : State) : Option State :=
  let n := readLE a.mem (a.regs 10) 8
  if a.pc = btcdRV64NewObjectBase ∧ a.regs 1 = btcdRV64CalcSignatureHashBase + 96 ∧
      a.regs 2 = signingSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = btcdRV64SingleTypeBase ∧ n = 32 ∧ readLE a.mem (a.regs 10 + 8) 8 = 0 then
    some (resume a singlePtr (bufferHeap signingSP singlePtr n scratch a.mem))
  else none

/-- The allocator gives a zeroed result without disturbing the
earlier live objects or the caller's stack. -/
structure SingleGrant (scratch : Memory) (a b : State) : Prop where
  /-- The explicit service is used at the reached request. -/
  reply : singleReply scratch a = some b
  /-- Resumption preserves every preceding live byte. -/
  caller : Next.Resumes (bufferLive signingSP singlePtr) a b
  /-- The allocation returns the designated fresh address. -/
  ptr : b.regs 10 = singlePtr
  /-- The whole pattern and deletion buffers precede this allocation. -/
  after : deletionPtr.toNat + 25 ≤ singlePtr.toNat
  /-- The full allocation is fresh, aligned and writable. -/
  fresh : Allocated permissions (bufferLive signingSP singlePtr) signingSP singlePtr 32
  /-- Each of the 32 allocated bytes is zero. -/
  clear : ∀ i, i < 32 → b.mem (singlePtr + word i) = 0
  /-- The runtime may overwrite this writable private stack. -/
  stack : Span permissions.writable 0x7000 (signingSP.toNat - 0x7000)

/-- The reached typed call receives the fresh zeroed array for
every choice of private stack bytes below the caller's saved link. -/
theorem SingleRequest.grant (ask : SingleRequest v a) (scratch : Memory) :
    ∃ b, SingleGrant scratch a b := by
  have space : Allocated permissions (bufferLive signingSP singlePtr) signingSP singlePtr 32 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume a singlePtr (bufferHeap signingSP singlePtr 32 scratch a.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ space⟩, rfl, by decide, space,
    ?_, writable (by decide) (by decide)⟩
  case refine_2 =>
    intro i hi
    change bufferHeap signingSP singlePtr 32 scratch a.mem _ = 0
    unfold bufferHeap
    apply LegacyBuffer.clear_byte
    exact hi
  obtain ⟨pc, link, sp, g, arg, _⟩ := ask.call
  unfold singleReply
  dsimp only
  rw [arg, ask.typed.size]
  exact ite_eq_left ⟨pc, link, sp, g, by rw [sp, g, ask.guard]; decide, rfl, rfl,
    ask.typed.ptrs⟩

/-- The allocator also preserves all the protected image and input bytes. -/
theorem SingleGrant.kept (alloc : SingleGrant scratch a b) :
    Core.Heap.Preserved live old 296 a.mem b.mem := by
  intro x n span gap
  exact alloc.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
