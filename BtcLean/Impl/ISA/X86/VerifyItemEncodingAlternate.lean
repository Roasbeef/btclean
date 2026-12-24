import BtcLean.Impl.ISA.X86.VerifyItemEncodingFailed
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagAlternate

/-!
  # The interpreter failure after DERSIG with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The interpreter consumes AL zero and reaches +1344 with the same two stack entries.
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

/-- The interpreter cleanup receives the actual failed helper RET,
the original two-item stack, empty alternate stack and DER error. -/
structure ItemEncodingFailure (flags : Script.Flags) (signature key : List UInt8)
    (ptr address array : Word) (s t u : State) : Prop where
  /-- The original signature call returned to the helper. -/
  encoding : EncodingReturned flags signature ptr array s t
  /-- The signature failed its required encoding check. -/
  failed : encodingAccepted flags signature = false
  /-- The caller takes the failure arm through the checked RET. -/
  path : ∃ v, Returns permissions t (· = v) ∧ v.pc = coreAMD64EvalScriptBase + 13704 ∧
    v.regs 0 = 0 ∧ CheckedTrace permissions v u
  /-- The complete path starts from CHECKSIG +648. -/
  trace : CheckedTrace permissions s u
  /-- Cleanup starts at the linked interpreter site. -/
  pc : u.pc = coreAMD64EvalScriptBase + 1344
  /-- Both calls have returned to the original interpreter frame. -/
  frame : u.fsBase = 0x6000 ∧ u.regs 4 = sp ∧ u.regs 5 = sp + 1840
  /-- Both alternate stack cursors and the returned bit are zero. -/
  alt : u.regs 13 = 0 ∧ u.regs 14 = 0 ∧ u.regs 15 = 0
  /-- No writes occurred after the signature encoding RET. -/
  mem : u.mem = t.mem
  /-- The actual status address contains the DER error. -/
  status : readLE u.mem (registers 9) 4 = 23
  /-- Both original stack items remain live. -/
  stack : ItemStack permissions live u.mem sp array 4 [(ptr, signature), (address, key)]

/-- The failure arm consumes the actual AL and the two empty
alternate stack words before reaching interpreter cleanup. -/
theorem EncodingReturned.itemCleanup
    (run : EncodingReturned flags signature ptr array s t)
    (h : ItemEncodingInput flags signature key array ptr address s)
    (frame : EncodingFrame s.mem) (bad : encodingAccepted flags signature = false)
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem) :
    ∃ u, ItemEncodingFailure flags signature key ptr address array s t u := by
  obtain ⟨v, ret, steps, pc, tls, mem, top, bp, bit, status⟩ := EncodingReturned.itemFail run h
      frame bad
  have ex := executable (a := coreAMD64EvalScriptBase) (n := coreAMD64EvalScript.size)
    (by decide) (by decide +kernel)
  have code := Eval.preserve (run.trace.trans steps) image ex
  have branch := region_mapped code 13704 74
  have useBranch := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Checker.key_eq] at branch useBranch
  obtain ⟨_, w, path, dest, fs, same, rsp, saved, no⟩ :=
    Eval.Strict.failCall (f := v.flags) (fs := v.fsBase) branch useBranch rfl top bp bit
  rw [VectorFrame.addZero] at path
  erw [← pc] at path
  have trace : CheckedTrace permissions v w := path
  have reload := region_mapped (Eval.preserve trace code ex) 14113 19
  have useLoad := region_span ex (by decide +kernel : 14113 + 19 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Strict.reload_eq] at reload useLoad
  have alt := (run.saved frame).alt
  rw [← mem, ← same] at alt
  obtain ⟨_, u, rest, target, thread, unchanged, stack, rbp, start, flag, stop⟩ :=
    Eval.Strict.failReload (f := w.flags) (fs := w.fsBase) reload useLoad rfl rsp saved no
      (readable (by decide)) alt.1 alt.2
  rw [VectorFrame.addZero] at rest
  erw [← dest] at rest
  have full := trace.trans rest
  have reads := unchanged.trans (same.trans mem)
  refine ⟨u, run, bad, ⟨v, ret, pc, bit, full⟩, run.trace.trans (steps.trans full),
    target, ⟨thread.trans (fs.trans tls), stack, rbp⟩, ⟨start, flag, stop⟩,
    reads, by rw [unchanged, same, status], ?_⟩
  rw [reads]
  apply h.stack.after
  · apply h.stack.header.after
    intro j hj
    exact run.reads _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 (sp + 1984#64) 24).field j _ hj)
      (fun _ => (separate (by decide) (by decide) (by decide) :
        DisjointRead (registers 9) 4 (sp + 1984#64) 24).field j _ hj)
  intro a n away
  exact run.reads _ _ (away _ _ (held (by decide))) (fun _ => away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
