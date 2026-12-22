import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.X86.ExecuteSignatureLength
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The actual x86-64 signature length branches under DERSIG

  The checker reads the constructor's flag word after saving both
  the incoming frame pointer and the signature data pointer.

  Checked claims:
  * Both signed comparisons use the represented signature prefix length.
  * The method byte, return link, slice and selected engine fields survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8} {sig : List UInt8}
  {m : Memory} {a s t u : State} {flags : Script.Flags}

/-- The DERSIG prologue reaches the selected error or content branch
and preserves the signature, the engine and the parser return address. -/
structure SignatureLength (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (method : UInt8) (t u v : State) : Prop where
  /-- All instructions and accesses came from the reached encoding call. -/
  trace : CheckedTrace permissions u v
  /-- The actual body length selects the next instruction. -/
  pc : v.pc = btcdAMD64CheckSignatureEncodingBase +
    (if signature.data.dropLast.length < 8 then 1249
     else if 72 < signature.data.dropLast.length then 1185 else 74)
  /-- The stack and frame pointers belong to the new activation. -/
  stack : v.regs 4 = valueFrame ∧ v.regs 5 = valueFrame + 40
  /-- The goroutine, TLS and XMM15 registers remain unchanged. -/
  thread : v.regs 14 = 0x6000 ∧ v.fsBase = u.fsBase ∧
    v.regs 46 = u.regs 46 ∧ v.regs 47 = u.regs 47
  /-- The actual loaded word is the original consensus argument. -/
  flagsWord : v.regs 2 = btcdFlagArgument flags
  /-- The receiver is the selected engine. -/
  engine : v.regs 0 = window 0
  /-- The live slice designates just the bytes before the saved method. -/
  args : v.regs 3 = t.regs 7 ∧ v.regs 1 = word signature.data.dropLast.length ∧
    v.regs 7 = t.regs 8
  /-- The complete payload remains readable at the live data pointer. -/
  bytes : ParserSlice v.mem (v.regs 3) (t.regs 6) signature.data
  /-- The two stores save the frame and operand pointers. -/
  spills : v.mem = encodingWrites u.mem valueFrame u.regs
  /-- The nested return link remains in the original stack slot. -/
  link : readLE v.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The hash-type word is unchanged. -/
  saved : (readLE v.mem (valueFrame + 92) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The reached state retains the complete engine fields. -/
  fields : ConstructorView m v.mem flags i
  /-- The caller's protected memory is intact. -/
  kept : Core.Heap.Preserved live old 296 m v.mem
  /-- The linked checker remains executable at the branch destination. -/
  code : Loaded live old v.mem btcdAMD64CheckSignatureEncodingBase
    btcdAMD64CheckSignatureEncoding
    (UserSpan permissions.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)

/-- The original DERSIG word and actual prefix length select the next
branch without reading or writing any signature data. -/
theorem EncodingRequest.length (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) (on : flags.derSig = true) :
    ∃ v, SignatureLength m flags i signature method t u v := by
  have code := entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl
  have site : EncodingSite btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding
      1313 := .inl ⟨rfl, rfl, rfl⟩
  obtain ⟨_, start, top, _, _, _, _, _, _, data, _, capacity, _⟩ := entry.call
  obtain ⟨b, load, pc, stack, value, vm, ptr, count, cap, bp, g, tls, lo, hi, heap⟩ :=
    site.load (sp := valueFrame) (bits := btcdFlagArgument flags) code.1 code.2.1
      (writable (by decide) (by decide))
      (by rw [entry.state.g]; exact readable (by decide))
      (by rw [entry.state.g, entry.guard]; decide) start top
      (by rw [entry.engine]; exact readable (by decide))
      (by rw [entry.engine]; simpa using entry.fields.argument)
      (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
  rw [btcdFlagArgument_stored] at value
  obtain ⟨_, v, route, branch, regs, fs, same⟩ :=
    signatureLength (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve load code.1 code.2.1) code.2.1
      (by rw [value]; exact (btcdFlagArgument_der flags).2.trans on)
      (count.trans entry.prefixBytes.1)
      (by rw [List.length_dropLast]; exact (Nat.sub_le _ _).trans entry.sigBytes.2.2.2.2)
  rw [← pc] at route
  have spills := same.trans heap
  have frame : Scan.Framed u.mem v.mem valueFrame 72 := by
    rw [spills]
    iterate 2 apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  have kept : Core.Heap.Preserved live old 296 u.mem v.mem :=
    fun _ _ span gap => frame _ _ (outside (by decide) (by decide) span gap)
  have pointer : v.regs 3 = t.regs 7 := by rw [regs, ptr, data]
  refine ⟨v, load.trans route, branch, ?_, ?_, ?_, ?_, ?_, ?_, spills, ?_, ?_, ?_,
    entry.kept.trans kept, code.after kept⟩
  · rw [regs]
    exact ⟨stack, bp⟩
  · rw [regs]
    exact ⟨g.trans entry.state.g, fs.trans tls, lo, hi⟩
  · rw [regs, value]
  · rw [regs, vm, entry.engine]
  · rw [regs, ptr, data, count, entry.prefixBytes.1, cap, capacity]
    exact ⟨rfl, rfl, rfl⟩
  · rw [pointer]
    have gap := (parser.separatedAt (atAddr := valueFrame) (count := 72) verifier seq
      (separate (by decide) (by decide) (by decide))).2
    have bytes := entry.sigBytes
    exact ⟨bytes.1, bytes.2.1, fun j hj =>
      (frame.byte gap hj).trans (bytes.2.2.1 j hj), bytes.2.2.2⟩
  · simp (disch := decide) only [spills, encodingWrites, Btcd.RiscV.DisjointRead.read_field]
    exact entry.link
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact entry.state.saved.1
  apply entry.fields.after
  intro addr n read
  exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
