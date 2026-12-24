import BtcLean.Impl.ISA.X86.EngineWitnessFlagLength
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyEncoding

/-!
  # The x86-64 DERSIG length branch with an empty key

  The linked checker reads the engine word and branches on the signature
  prefix length. Its signature argument uses the usual nonempty slice.

  Checked claims:
  * With DERSIG set, the empty-key parser reaches the existing checked
    signature length state with the original signature bytes and method.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {op : UInt8} {method : UInt8} {sig : List UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- With DERSIG set, the checker takes the short, long or in-range branch
for the exact prefix while retaining the caller's engine and links. -/
theorem EmptyKeyEncodingRequest.length
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
    (on : flags.derSig = true) :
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
    have gap := entry.parser.signatureGap (addr := valueFrame) (n := 72)
      (separate (by decide) (by decide) (by decide))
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
