import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigBase

/-!
  # The legacy verifier receives the x86-64 unlocking slices

  Checked claims:
  * Both real nipN returns, legacy branches, object clears and the constructor
    CALL use the same installed memory and preceding service choices.
  * Every byte of both arguments is the selected input's actual script data.
  * Execution ends at the mapped entry before any signature parsing.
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

/-- The linked path to the legacy verifier constructor, including
the source words and bytes of the two received slices. -/
structure BaseVerifier (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (s v : State) : Prop where
  /-- The two pops supply the input to the checked legacy branch. -/
  path : ∃ t, CheckSigPopped m sig signature key s t ∧
    BaseCall permissions checkFrame (window 0) t v
  /-- The exact signature and public key inhabit these argument registers. -/
  words : v.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    v.regs 3 = word key.data.length ∧
    v.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    v.regs 7 = sliceBase 0xc000 0 sig.length signature.opcode ∧
    v.regs 6 = word signature.data.length ∧ v.regs 8 = sliceCapacity 0 sig.length signature.opcode
  /-- Both actual argument pointers address their represented bytes. -/
  contents : (∀ j (hj : j < key.data.length),
      v.mem (v.regs 0 + word j) = key.data[j].toBitVec) ∧
    ∀ j (hj : j < signature.data.length),
      v.mem (v.regs 7 + word j) = signature.data[j].toBitVec
  /-- The fixed transaction and script fields have their constructor values. -/
  fixed : FromConstructor m i sig h v.mem
  /-- The loaded data outside the private frame is retained. -/
  kept : Core.Heap.Preserved live old 296 m v.mem
  /-- The legacy constructor is loaded at its checked entry point. -/
  loaded : CheckSigCode v.mem

/-- After clearing the two temporary objects the actual argument
registers supply the same key and signature as the two linked pops. -/
theorem CheckSigPopped.arguments (popped : CheckSigPopped m sig signature key s t)
    (run : BaseCall permissions checkFrame (window 0) t v)
    (unlock : PushSequence sig [signature, key])
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    (v.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
      v.regs 3 = word key.data.length ∧
      v.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode ∧
      v.regs 7 = sliceBase 0xc000 0 sig.length signature.opcode ∧
      v.regs 6 = word signature.data.length ∧
      v.regs 8 = sliceCapacity 0 sig.length signature.opcode) ∧
    ((∀ j (hj : j < key.data.length),
        v.mem (v.regs 0 + word j) = key.data[j].toBitVec) ∧
      ∀ j (hj : j < signature.data.length),
        v.mem (v.regs 7 + word j) = signature.data[j].toBitVec) ∧
    Core.Heap.Preserved live old 296 m v.mem := by
  have frame := baseFrame run
  have kept : Core.Heap.Preserved live old 296 m v.mem := by
    intro a n live gap
    exact (frame a n (outside (by decide) (by decide) live gap)).trans
      (popped.kept a n live gap)
  have first := run.signature.1.trans popped.signatureWords.1
  have second := run.key.1.trans popped.keyWords.1
  refine ⟨
    ⟨second, run.key.2.1.trans popped.keyWords.2.1, run.key.2.2.trans popped.keyWords.2.2,
      first, run.signature.2.1.trans popped.signatureWords.2.1,
      run.signature.2.2.trans popped.signatureWords.2.2⟩, ?_, kept⟩
  have away : DisjointRead checkFrame 1400 0xc000 sig.length :=
    outside (by decide) (by decide) src.backing src.outside.1
  obtain ⟨a, sa, ha⟩ := popped.first.source (unlock.bounds signature (by simp)).1
  obtain ⟨b, sb, hb⟩ := popped.second.source (unlock.bounds key (by simp)).1
  rw [first, second]
  exact ⟨fun j hj => (frame.byte (sb.symm ▸ away.field b _ hb) hj).trans
      (popped.second.contents j hj),
    fun j hj => (frame.byte (sa.symm ▸ away.field a _ ha) hj).trans
      (popped.first.contents j hj)⟩

/-- When the digest matches, the legacy constructor receives the
same input's key and signature, together with its original engine. -/
theorem CheckSigCall.verifier (call : CheckSigCall m sig h signature key z s)
    (code : CheckSigCode s.mem) (fixed : FromConstructor m i sig h s.mem)
    (unlock : PushSequence sig [signature, key])
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ v, BaseVerifier m i sig h signature key s v := by
  obtain ⟨t, popped⟩ := call.popped code src
  obtain ⟨v, run, held⟩ := popped.base code fixed unlock
  obtain ⟨words, contents, kept⟩ := popped.arguments run unlock src
  exact ⟨v, ⟨t, popped, run⟩, words, contents, held, kept, CheckSigCode.ofImage ok kept⟩

/-- With the script and runtime images installed, every permitted hash
service response leads to the linked legacy constructor on a match. -/
theorem baseVerifierIn
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v, BaseVerifier m i sig h signature key s v := by
  apply CheckSigThroughIn.continueWith (installedCheckSig valid fit unlock size same ok)
  intro z s call code fixed _
  exact call.verifier code fixed unlock (installedInputs unlock size ok).1 ok

/-- The original image reaches the same constructor on every matching
key hash in the full range of the original selected-input fixture. -/
theorem baseVerifier (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v, BaseVerifier m i sig h signature key s v :=
  baseVerifierIn valid fit unlock size same (.stock (DigestLayout.ordered valid fit
    (unlock.pairLength.trans (by decide)) ((keyHashLength size).le.trans (by decide))))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
