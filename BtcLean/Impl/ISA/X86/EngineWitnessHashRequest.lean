import BtcLean.Impl.ISA.X86.EngineWitnessHashFrame

/-!
  # The x86-64 P2PKH public key at the first hash allocation

  Checked claims:
  * The constructor, two pushes, OP_DUP and OP_HASH160 reach
    runtime.newobject on the same selected input.
  * The pop saved the selected key bytes, length and capacity.
    The signature and original key remain on the main stack.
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

/-- The checked request includes the allocator entry and the actual
popped slice, prior to any allocator response or digest computation. -/
def RequestAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (v out : State) : Prop :=
  HashRunAt m i sig h signature key v ∧ AtRequest sig signature key v out ∧
    Core.Heap.Preserved live old 296 m out.mem ∧
    Loaded live old out.mem btcdAMD64NewObjectBase btcdAMD64NewObject
      (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size) ∧
    readLE out.mem (out.regs 4) 8 = btcdAMD64OpcodeHash160Base + 78 ∧
    readLE out.mem (hashFrame + 400) 8 = btcdAMD64DispatchOpcodeBase + 2437 ∧
    readLE out.mem (hashFrame + 440) 8 = window 0 ∧
    readLE out.mem (window 0 + 376) 8 = 2 ∧ readLE out.mem (window 0 + 160) 8 = 1 ∧
    SliceAt out.mem (window 0 + 288) (window 2) 2 1003 ∧
    PushItem permissions out.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions out.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key ∧
    0 < key.data.length ∧ key.data.length ≤ 520 ∧
    readLE out.mem (hashFrame + 360) 8 = word key.data.length ∧
    readLE out.mem (hashFrame + 368) 8 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    readLE out.mem (hashFrame + 376) 8 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    ∀ j (hj : j < key.data.length),
      out.mem (readLE out.mem (hashFrame + 376) 8 + word j) = key.data[j].toBitVec

/-- The original extended layout reaches a checked allocation request. -/
def RequestRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := HashLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ v out, RequestAt m i sig h signature key v out

/-- The allocation records the selected key and preserves the two
earlier slots and caller links on any such initialized layout. -/
theorem HashRunAt.requestAt (run : HashRunAt m i sig h signature key v)
    (unlock : PushSequence sig [signature, key])
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (env : Setup permissions live old m)
    (req : AtRequest sig signature key v out)
    (head : SliceAt out.mem (window 0 + 288) (window 2) 2 1003)
    (link : readLE v.mem (hashFrame + 400) 8 = btcdAMD64DispatchOpcodeBase + 2437)
    (before : Core.Heap.Preserved live old 296 m v.mem) :
    RequestAt m i sig h signature key v out := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have kept := req.keeps before
  obtain ⟨_, _, _, _, _, _, _, _, _, charge, index, original, top, _⟩ := id run
  have first := req.item src small before original (by decide)
  have second := req.item src small before top (by decide)
  obtain ⟨ret, len, cap, ptr, _, caller, receiver⟩ := req.saved frameApart
  obtain ⟨pos, bound⟩ := unlock.bounds key (by simp)
  refine ⟨run, req, kept, env.allocator.after kept,
    by rw [req.top, ret], caller.trans link, receiver, ?_, ?_, head, first, second,
    pos, bound, len, cap, ptr, ?_⟩
  · exact (req.keep (frameApart.field 376 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 376) (by decide))).trans charge
  · exact (req.keep (frameApart.field 160 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 160) (by decide))).trans index
  intro j hj
  rw [ptr]
  exact second.contents j hj

/-- For the selected pair of nonempty unlocking pushes and a P2PKH
locking script, the first hash allocation saves exactly the key,
retaining the original two items and the real return links. -/
theorem request (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    RequestRun i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have ok := HashLayout.ordered valid fit small ((keyHashLength size).le.trans (by decide))
  obtain ⟨v, run, code⟩ := mapped valid fit unlock size
  obtain ⟨out, req, head, link, before⟩ := run.allocate ok code
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  exact ⟨v, out, run.requestAt unlock src (HashLayout.setup ok) req head link before⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
