import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerCopy

/-!
  # The x86-64 signer resumes its caller with the measured hash

  Checked claims:
  * The checked return forwards a 32-byte slice backed by the original allocation.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The signer returns the contents of the actual driver output.
The original signing call still identifies the live verifier and engine. -/
structure SignerReturned (u t y : State) : Prop where
  /-- The verifier resumes at its original return link. -/
  pc : y.pc = btcdAMD64BaseSigVerifierVerifyBase + 101
  /-- The saved frame pointer and all reserved registers survive. -/
  caller : y.regs 4 = removalSP + 8 ∧ y.regs 5 = removalSP + 160 ∧
    y.regs 14 = 0x6000 ∧ y.fsBase = u.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0
  /-- The measured pointer, length and capacity agree with the allocation. -/
  slice : y.regs 0 = singlePtr ∧ y.regs 3 = 32 ∧ y.regs 1 = 32
  /-- The two vectors were copied in full. -/
  mem : y.mem = copyFields t.mem (signingSP + 8) singlePtr 4
  /-- The earlier stack and saved caller words are retained. -/
  frame : SignerFrame u y
  /-- The result read through the returned slice is the caller's digest. -/
  bytes : ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
    ShaReply.argument t.mem (t.regs 4) 32

/-- The ordinary signer restores its caller using both actual saved
words and the original allocation under the active permissions. -/
theorem DriverReturned.finish (state : DriverReturned v t)
    (source : LegacyHashAt m body i hash sig method j s u)
    (frame : SignerFrame u t) (allocation : SigningGrant scratch k g)
    (prev : permissions.Within p) :
    ∃ a y, CheckedTrace p t a ∧ Returns p a (· = y) ∧ SignerReturned u t y := by
  obtain ⟨a, run, pc, sp, thread, fs, lo, hi, ptr, mem⟩ := state.fill source frame allocation prev
  have kept : Core.Heap.Preserved live old 296 t.mem a.mem := mem.symm ▸ signerCopy_kept _
  have held : SignerFrame u a := by
    apply frame.after kept fs
    intro addr n _ endAt
    rw [mem]
    exact copyFields_span _ _ _ 4 4 (by decide) (by decide) _ _
      (separate (by decide) (endAt.trans (by decide)) (.inr (endAt.trans (by decide))))
  have img := source.code.after held.kept
  obtain ⟨last, y, path, fetch, step, pos, top, bp, gor, tls, l, h, eq, ax, len, cap⟩ :=
    wireSignerExit (p := p) (sp := signingSP) (r := a.regs) (f := a.flags) (fs := a.fsBase)
      img.1 (img.2.1.mono fun addr seen => ⟨seen.1, prev.1 addr seen.2⟩)
      (cloneRead prev (by decide)) sp held.link
  rw [← pc] at path
  have result := ax.trans ptr
  refine ⟨a, y, run, ⟨last, y, path, fetch, step, rfl⟩, pos,
    ⟨top, bp.trans held.base, gor.trans thread, tls.trans held.fs, l.trans lo, h.trans hi⟩,
    ⟨result, len, cap⟩, eq.trans mem, ?_, ?_⟩
  · exact ⟨eq.symm ▸ held.upper, eq.symm ▸ held.kept, tls.trans held.fs,
      eq.symm ▸ held.base, eq.symm ▸ held.link⟩
  rw [result, len, eq, mem, driverCopyArgument, state.caller.1]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
