import RattleEncodingCaller

/-!
  # The existing SignatureLength witness on the actual processor path

  The same measured input, stack stores and engine fields appear in
  the linked witness. Each DERSIG path preserves the body pointer and
  length. The arithmetic flags at the caller may be arbitrary.

  Checked claims:
  * The short error takes eleven cycles from entry.
  * The upper-bound error and content path each take fourteen cycles.
  * The reached state satisfies the existing SignatureLength record.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add _
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero _

private theorem length_from_receiver {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (enabled : (withFlags m r 2).getLsbD 6 = true) (size : r 1 = word n) (small : n < 2 ^ 63) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, f, m, fs⟩ (fun k t =>
      k = (if n < 8 then 5 else 8) ∧
      t.pc = btcdAMD64CheckSignatureEncodingBase +
        (if n < 8 then 1249 else if 72 < n then 1185 else 74) ∧
      t.regs = withFlags m r ∧ t.fsBase = fs ∧ t.mem = m) := by
  rattle_block mapped 25
  simp only [zeroAdd, addZero]
  refine ⟨receiver, aligned, ?_⟩
  apply (signature_flags (r := withFlags m r) mapped ex).thenRun
  rintro k ⟨pc, regs, flags, mem, base⟩ ⟨count, atPC, regsEq, fsEq, memEq⟩
  dsimp only at atPC regsEq fsEq memEq
  simp only [checksHeader, flagCycles, enabled, Bool.true_or, ↓reduceIte] at atPC count
  subst k pc regs base mem
  refine (signature_bounds (r := withFlags m r) mapped ex size small).mono ?_
  rintro j t ⟨cycles, shape⟩
  exact ⟨by rw [cycles]; split <;> rfl, shape⟩

/-- The DERSIG length test started at the actual caller's state reaches
the exact linked SignatureLength witness after eleven or fourteen cycles. -/
theorem parser_signature_length
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) (on : flags.derSig = true) :
    Segment permissions { u with flags := .unknown } (fun k v =>
      k = (if signature.data.dropLast.length < 8 then 11 else 14) ∧
      SignatureLength m flags i signature method t u v) := by
  have h := parser_encoding_input entry parser verifier seq
  let args := encodingRegs u.regs valueFrame
  have bits := receiver_flags (r := args) h.word
  have enabled := (congrArg (fun x : Word => x.getLsbD 6) bits).trans
    ((Spend.btcdFlagArgument_der flags).2.trans on)
  have len := length_from_receiver (r := args) (f := (encodingStartState u valueFrame).flags)
    (fs := u.fsBase) h.code h.ex h.receiver h.wordAligned enabled h.size h.small
  refine (h.fromBody len).mono ?_
  rintro k v ⟨trace, j, total, count, branch, regs, fs, spills⟩
  have frame : Scan.Framed u.mem v.mem valueFrame 72 := by
    rw [spills]
    iterate 2 apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  have kept : Core.Heap.Preserved live old 296 u.mem v.mem :=
    fun _ _ span gap => frame _ _ (outside (by decide) (by decide) span gap)
  obtain ⟨_, _, _, _, _, _, _, _, _, data, _, capacity, _⟩ := entry.call
  have code := entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl
  refine ⟨by rw [total, count]; split <;> rfl, trace, branch, ?_, ?_, ?_, ?_, ?_, ?_,
    spills, ?_, ?_, ?_, entry.kept.trans kept, code.after kept⟩
  · rw [regs]
    exact ⟨rfl, rfl⟩
  · rw [regs]
    exact ⟨entry.state.g, fs, rfl, rfl⟩
  · rw [regs]
    exact bits
  · rw [regs]
    exact entry.engine
  · rw [regs]
    exact ⟨data, entry.prefixBytes.1, capacity⟩
  · rw [regs, spills]
    exact ⟨entry.sigBytes.1, h.payload.access, h.payload.source, entry.sigBytes.2.2.2⟩
  · rw [spills, encoding_link, entry.link]
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact entry.state.saved.1
  apply entry.fields.after
  intro addr n read
  exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

#assert_axioms parser_signature_length

end BtcLean.Impl.ISA.X86.Rattle
