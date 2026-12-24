import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParser

/-!
  # The x86-64 signature encoding call with an empty key

  The method byte comes from the nonempty signature. The parser saves
  the empty key descriptor in its own frame before checking the prefix.

  Checked claims:
  * The linked encoding call receives the exact signature prefix.
  * The three saved key words contain the original pointer, length and capacity.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {sig : List UInt8} {signature : Script.Token} {op method : UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- The linked call from the empty-key parser enters the encoding
checker with the method byte and the original signature prefix. -/
structure EmptyKeyEncodingRequest (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig : List UInt8) (signature : Script.Token) (op : UInt8)
    (s t u : State) (method : UInt8) : Prop where
  /-- The parser holds both original slice descriptors and all three links. -/
  parser : EmptyKeyParserCall m flags i sig signature op s t
  /-- The separate method byte is the original signature's final byte. -/
  last : signature.data.getLast? = some method
  /-- The parser makes the linked encoding call. -/
  call : EncodingCall permissions valueFrame t u
  /-- The stack link points back to the actual parser. -/
  link : readLE u.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The parser keeps the method word and all argument spills in its frame. -/
  state : EncodingState t u method
  /-- The complete original signature remains readable. -/
  sigBytes : ParserSlice u.mem (t.regs 7) (t.regs 6) signature.data
  /-- The check sees every byte up to the final method byte. -/
  prefixBytes : u.regs 1 = word signature.data.dropLast.length ∧
    (∀ j (hj : j < signature.data.dropLast.length),
      u.mem (u.regs 3 + word j) = signature.data.dropLast[j].toBitVec)
  /-- The receiver is still the selected engine. -/
  engine : u.regs 0 = window 0
  /-- The original thread guard remains available. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- The selected constructor fields retain their original values. -/
  fields : ConstructorView m u.mem flags i
  /-- All protected live caller regions remain unchanged. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- Every linked method remains available in executable memory. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old u.mem base bytes (UserSpan permissions.executable base bytes.size)


/-- A nonempty signature with an empty key enters the encoding checker,
including when the signature consists of only a method byte. -/
theorem EmptyKeyParserCall.encoding
    (entry : EmptyKeyParserCall m flags i sig signature op s t) :
    ∃ method u, EmptyKeyEncodingRequest m flags i sig signature op s t u method := by
  have sg : DisjointRead valueFrame 200 (t.regs 7) signature.data.length :=
    entry.signatureGap (separate (by decide) (by decide) (by decide))
  obtain ⟨positive, sig, free, method, last, byte⟩ := entry.sigBytes.last sg
  have code := entry.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl
  obtain ⟨pc, top, _, thread⟩ := entry.entry
  obtain ⟨u, call⟩ := callEncodingWith (sp := valueFrame) code.1 code.2.1
    (writable (by decide) (by decide))
    (by rw [thread]; exact readable (by decide))
    (by rw [thread, entry.guard]; decide)
    pc top (by rw [entry.engine]; exact readable (by decide))
    (by rw [entry.engine]; simpa using entry.fields.argument)
    (btcdFlagArgument_hashType flags).2
    (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
    positive sig free
  obtain ⟨link, saved⟩ := encodingSaved call byte entry.links.1
  obtain ⟨_, _, _, bp, g, tls, lo, hi, vm, _⟩ := id call
  have state : EncodingState t u method :=
    ⟨bp, g.trans thread, ⟨tls, lo, hi⟩, saved, call.frame⟩
  have sb := entry.sigBytes.kept sg call
  refine ⟨method, u, entry, last, call, link, state, sb,
    sb.checkedPrefix call, vm.trans entry.engine,
    (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.guard,
    ?_, entry.kept.trans state.kept, fun j idx => (entry.code j idx).after state.kept⟩
  apply entry.fields.after
  intro addr n read
  exact call.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The parser spills the exact empty slice to the three original key slots. -/
theorem EmptyKeyEncodingRequest.keySlots
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method) :
    readLE u.mem (valueFrame + 144) 8 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    readLE u.mem (valueFrame + 152) 8 = 0 ∧
    readLE u.mem (valueFrame + 160) 8 = sliceCapacity signature.byteSize sig.length op := by
  obtain ⟨_, _, _, _, ptr, len, cap, _⟩ := entry.state.saved
  obtain ⟨p, n, c, _⟩ := entry.parser.keyWords
  exact ⟨ptr.trans p, len.trans n, cap.trans c⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
