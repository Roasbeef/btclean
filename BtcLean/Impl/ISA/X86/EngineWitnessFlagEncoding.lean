import BtcLean.Impl.ISA.X86.EngineWitnessFlagParser
import BtcLean.Impl.ISA.X86.EngineWitnessEncodingState
import BtcLean.Impl.ISA.Spend.EncodingFlags

/-!
  # The flagged x86-64 signature encoding call

  The last byte selects a hash type and stays in the caller's
  frame. The linked checker receives a slice one byte shorter.

  Checked claims:
  * The checked CALL installs the parser's return link and argument spills.
  * The selected flag word, input fields and full slices survive the call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {sig : List UInt8} {signature key : Script.Token}
  {m : Memory} {a s t : State} {flags : Script.Flags}

/-- Both parser arguments occupy subranges of the original unlocking
script, so every frame outside that script misses both arguments. -/
theorem ParserCall.separatedAt {atAddr : Word} {count : Nat}
    (entry : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (unlock : PushSequence sig [signature, key])
    (free : DisjointRead atAddr count 0xc000 1050) :
    DisjointRead atAddr count (t.regs 0) key.data.length ∧
    DisjointRead atAddr count (t.regs 7) signature.data.length := by
  obtain ⟨_, _, _, _, _, pk, _, _, sb, _⟩ := entry.path.2.1
  obtain ⟨_, popped, _⟩ := verifier.path
  obtain ⟨k, _, _, p, _⟩ := verifier.words
  have frame : DisjointRead atAddr count 0xc000 sig.length := by
    simpa using free.field 0 sig.length (by simpa using unlock.pairLength)
  obtain ⟨ki, addr, fit⟩ := popped.second.source entry.keyBytes.2.2.2.1
  obtain ⟨si, ptr, bound⟩ := popped.first.source entry.sigBytes.2.2.2.1
  rw [pk, sb, k, p, addr, ptr]
  exact ⟨frame.field ki _ fit, frame.field si _ bound⟩

/-- The signature encoding call retains the selected method byte,
the full signature and the exact prefix supplied to the actual checker. -/
structure EncodingRequest (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (t u : State) (method : UInt8) : Prop where
  /-- The separate method byte is the original signature's final byte. -/
  last : signature.data.getLast? = some method
  /-- The parser makes the linked encoding call. -/
  call : EncodingCall permissions valueFrame t u
  /-- The stack link points back to the actual parser. -/
  link : readLE u.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The parser keeps the method word and all argument spills in its frame. -/
  state : EncodingState t u method
  /-- The original key remains readable. -/
  keyBytes : ParserSlice u.mem (t.regs 0) (t.regs 3) key.data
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

/-- The parser always reaches the encoding check for a represented
signature, even when the prefix contains no bytes. -/
theorem ParserCall.encoding (entry : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (unlock : PushSequence sig [signature, key]) :
    ∃ method u, EncodingRequest m flags i signature key t u method := by
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := valueFrame) (count := 200)
    verifier unlock (separate (by decide) (by decide) (by decide))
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
  refine ⟨method, u, last, call, link, state, entry.keyBytes.kept kg call, sb,
    sb.checkedPrefix call, vm.trans entry.engine,
    (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.guard,
    ?_, entry.kept.trans state.kept, fun j idx => (entry.code j idx).after state.kept⟩
  apply entry.fields.after
  intro addr n read
  exact call.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
