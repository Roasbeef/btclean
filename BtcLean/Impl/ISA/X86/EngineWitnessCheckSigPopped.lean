import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigSaved

/-!
  # Selecting both scriptSig arguments in x86-64 CHECKSIG

  Checked claims:
  * The stack reaches depth zero, and the handler holds the two
    original scriptSig slices at its second nipN return.
  * This checkpoint precedes any signature verification.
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

/-- The returned signature slice and the actual spilled key slice
are readable in the memory following the second pop. The two old
headers retain their bytes but neither contributes to stack depth. -/
structure CheckSigPopped (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (s t : State) : Prop where
  /-- Both calls reached the indexed stack helper and returned. -/
  path : CheckTaken sig signature key s t
  /-- The linked execution stops after the second CALL. -/
  pc : t.pc = btcdAMD64OpcodeCheckSigBase + 113
  /-- The public key header remains at the three real spill slots. -/
  keyWords : readLE t.mem (checkFrame + 712) 8 =
      sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    readLE t.mem (checkFrame + 656) 8 = word key.data.length ∧
    readLE t.mem (checkFrame + 688) 8 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- The returned signature occupies RAX, RBX and RCX. -/
  signatureWords : t.regs 0 = sliceBase 0xc000 0 sig.length signature.opcode ∧
    t.regs 3 = word signature.data.length ∧ t.regs 1 = sliceCapacity 0 sig.length signature.opcode
  /-- All bytes under the two actual pointers match the selected input. -/
  contents : (∀ j (hj : j < signature.data.length),
      t.mem (t.regs 0 + word j) = signature.data[j].toBitVec) ∧
    ∀ j (hj : j < key.data.length),
      t.mem (readLE t.mem (checkFrame + 712) 8 + word j) = key.data[j].toBitVec
  /-- The VM pointer remains saved. The main stack is empty. -/
  empty : readLE t.mem (checkFrame + 1392) 8 = window 0 ∧ readLE t.mem (window 0 + 296) 8 = 0
  /-- The caller's protected inputs and text survive. -/
  kept : Core.Heap.Preserved live old 296 m t.mem
  /-- The former signature slot retains its original slice. -/
  first : PushItem permissions t.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The former key slot retains its original slice. -/
  second : PushItem permissions t.mem (window 2) 0xc000 sig.length signature.byteSize
    sig.length 1 key

/-- The installed body performs both pops and returns both original byte slices. -/
theorem CheckSigCall.popped (call : CheckSigCall m sig h signature key z s)
    (code : CheckSigCode s.mem)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ t, CheckSigPopped m sig signature key s t := by
  obtain ⟨t, taken⟩ := call.takeBoth code
  obtain ⟨kept, first, second⟩ := taken.items call src
  obtain ⟨ptr, len, cap, vm, depth⟩ := taken.saved
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pc, _, _, _, _, _, _, _, data, n, space, _⟩ := id taken
  refine ⟨t, taken, pc, ⟨ptr, len, cap⟩, ⟨data, n, space⟩, ?_, ⟨vm, depth⟩, kept, first, second⟩
  rw [data, ptr]
  exact ⟨first.contents, second.contents⟩

/-- For a matching hash, the two linked stack calls return the
same key and signature that were pushed by the selected scriptSig. -/
theorem checkSigPopped (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThrough i count sig h signature key fun s => ∃ t, CheckSigPopped
      (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)) sig signature key s t := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  apply CheckSigThrough.continueWith (checkSigLoaded valid fit unlock size same)
  intro z s call code _
  exact call.popped code src

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
