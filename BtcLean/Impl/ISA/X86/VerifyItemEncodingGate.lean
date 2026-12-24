import BtcLean.Impl.ISA.X86.VerifyItemEncodingInvocation
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagGate

/-!
  # Selecting the checked DERSIG call with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Only the consensus DERSIG bit selects the nested call on the actual signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- The checked helper enters the selected branch after loading the
caller-supplied vector and checking the full consensus flag word. -/
theorem ItemEncodingInput.gate (h : ItemEncodingInput flags signature key array ptr address s)
    (nonempty : signature ≠ []) :
    ∃ entry t, EncodingGate flags signature ptr array s entry t := by
  obtain ⟨entry, call, status⟩ := h.invoke
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  obtain ⟨_, z, saved, pc, tls, mem, top, arg, mask, err⟩ :=
    Eval.Encoding.signatureSaveStatus (sp := findSP) (fs := entry.fsBase) (f := entry.flags)
      (Eval.preserve call.trace h.helper ex) ex call.frame.1 (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.entry] at saved
  have trace : CheckedTrace permissions entry z := saved
  have seg := tls.trans call.frame.2.1
  have reads : Scan.Framed s.mem z.mem findSP 192 := mem.symm ▸ call.saves
  have gap : DisjointRead findSP 192 array 96 := h.stack.apart (held (by decide))
  obtain ⟨ne, _, _, beginAt, endAt⟩ := h.bytes nonempty
  rw [← reads array 8 (by simpa using gap.field 0 8 (by decide))] at beginAt
  rw [← reads (array + 8) 8 (gap.field 8 8 (by decide))] at endAt
  have diff : readLE z.mem array 8 ≠ readLE z.mem (array + 8) 8 := by
    rw [beginAt, endAt]
    intro eq
    have low : word signature.length = 0 := by
      simpa [BitVec.add_comm] using (congrArg (fun x => x - ptr) eq).symm
    have val := congrArg BitVec.toNat low
    have size := h.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at val
    exact ne (List.length_eq_zero_iff.mp val)
  have access : UserSpan permissions.readable array 96 := h.stack.storage.2.2.1.2.1
  obtain ⟨_, t, path, next, fs, updated, rsp, values⟩ :=
    Eval.Consensus.signatureFlags (fs := z.fsBase) (f := z.flags)
      (Eval.preserve (call.trace.trans trace) h.helper ex) ex top
      (arg.trans call.args.1) (mask.trans call.args.2)
      (by simpa using access.field 0 16 (by decide)) diff
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at path
  refine ⟨entry, t, call, status, trace.trans path, next, ?_, ⟨rsp, fs.trans seg⟩, ?_⟩
  · rw [updated, seg, reads _ _ (separate (by decide) (by decide) (by decide)), mem,
      signatureSaves]
  intro yes
  obtain ⟨bits, st, hi, lo⟩ := values yes
  exact ⟨bits, st.trans (err.trans status), hi.trans endAt, lo.trans beginAt⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
