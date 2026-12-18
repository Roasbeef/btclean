import BtcLean.Impl.ISA.X86.VerifyUnlockFlagDecision

/-!
  # Restoring the x86-64 signature check frame

  The nested DER call only modifies the low 96 bytes. The
  outer guard, six caller saves and original link lie above it.

  Checked claims:
  * Both return blocks recover the actual caller registers and the +662 link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- Either branch leaves the eight high slots containing the
measured guard, six original saved registers and return word. -/
theorem EncodingGate.words
    (g : EncodingGate flags signature ptr array s entry t)
    (path : EncodingDecision flags signature t u) :
    readLE u.mem (findSP + 120#64) 8 = readLE u.mem (u.fsBase + 40) 8 ∧
      readLE u.mem (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 662 ∧
      readLE u.mem (findSP + 136) 8 = entry.regs 3 ∧
      readLE u.mem (findSP + 144) 8 = entry.regs 5 ∧
      readLE u.mem (findSP + 152) 8 = entry.regs 12 ∧
      readLE u.mem (findSP + 160) 8 = entry.regs 13 ∧
      readLE u.mem (findSP + 168) 8 = entry.regs 14 ∧
      readLE u.mem (findSP + 176) 8 = entry.regs 15 := by
  have tls : readLE u.mem (u.fsBase + 40) 8 = readLE s.mem (0x6000 + 40) 8 := by
    have reads : Scan.Framed s.mem t.mem findSP 192 := by
      rw [g.mem, signatureSaves]
      exact Scan.Framed.write (by decide) g.call.saves
    rw [path.frame.2, path.reads _ _ (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide))]
    exact reads _ _ (separate (by decide) (by decide) (by decide))
  rw [tls]
  simp (disch := first | apply separate <;> decide | intro; apply separate <;> decide) only
    [path.reads, g.mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store,
      Scan.read_eight, g.call.mem]
  exact ⟨Scan.read_eight _ _ _, Scan.read_eight _ _ _, by repeat' constructor⟩

/-- Both return blocks check the outer guard and restore the same
registers. The enabled rejection leaves EAX at zero. -/
theorem EncodingDecision.leave
    (path : EncodingDecision flags signature t u)
    (g : EncodingGate flags signature ptr array s entry t)
    (h : EncodingInput flags signature key array ptr address s) :
    Returns permissions u (fun w =>
      w.pc = coreAMD64EvalCheckSigBase + 662 ∧ w.mem = u.mem ∧ w.fsBase = 0x6000 ∧
      w.regs 4 = helperSP ∧ w.regs 0 = (if encodingAccepted flags signature then 1 else 0) ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → w.regs j = s.regs j) := by
  obtain ⟨guard, link, bx, bp, a, b, c, d⟩ := g.words path
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  have code := Eval.preserve (g.call.trace.trans (g.trace.trans path.trace)) h.helper ex
  have chosen := path.pc
  have tls : UserSpan permissions.readable (u.fsBase + 40) 8 := by
    rw [path.frame.2]
    exact readable (by decide)
  have restore : Returns permissions u (fun w =>
      w.pc = readLE u.mem (findSP + 184) 8 ∧ w.mem = u.mem ∧ w.fsBase = u.fsBase ∧
      w.regs 4 = findSP + 192 ∧
      w.regs 0 = (if encodingAccepted flags signature then 1 else 0) ∧
      w.regs 3 = readLE u.mem (findSP + 136) 8 ∧ w.regs 5 = readLE u.mem (findSP + 144) 8 ∧
      w.regs 12 = readLE u.mem (findSP + 152) 8 ∧ w.regs 13 = readLE u.mem (findSP + 160) 8 ∧
      w.regs 14 = readLE u.mem (findSP + 168) 8 ∧ w.regs 15 = readLE u.mem (findSP + 176) 8 ∧
      w.regs 48 = u.regs 48) := by
    cases yes : encodingAccepted flags signature
    · have run := Eval.Consensus.failedReturn (f := u.flags) code ex (path.error yes).1
        path.frame.1 (readable (by decide)) tls guard (by rw [link]; decide)
      rw [yes] at chosen
      change u.pc = coreAMD64CheckSignatureEncodingBase + 111 at chosen
      rw [← chosen] at run
      exact run
    have run := Eval.Encoding.signatureReturn (f := u.flags) code ex path.frame.1
      (readable (by decide)) tls guard (by rw [link]; decide)
    rw [yes] at chosen
    change u.pc = coreAMD64CheckSignatureEncodingBase + 106 at chosen
    rw [← chosen] at run
    exact run
  obtain ⟨v, w, run, decoded, ret, target, same, fs, top, bit, x, y, r, q, k, m, _⟩ := restore
  refine ⟨v, w, run, decoded, ret, target.trans link, same, fs.trans path.frame.2,
    top, bit, ?_⟩
  intro j hj
  refine Eq.trans ?_ (g.call.saved j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> solve
    | exact x.trans bx | exact y.trans bp | exact r.trans a
    | exact q.trans b | exact k.trans c | exact m.trans d

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
