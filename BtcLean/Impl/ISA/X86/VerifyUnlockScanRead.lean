import BtcLean.Impl.ISA.X86.VerifyUnlockScanAt

/-!
  # A linked GetScriptOp invocation during signing

  The two passes differ only in the call site and nonvolatile
  values. The reader's null-vector return supplies the next iterator.

  Checked claims:
  * Both linked calls and the reader's actual return implement
    the token result for the suffix at the saved cursor.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

/-- The null-output reader returns the iterator, opcode and status
for this suffix, preserving the caller's loop registers and frame. -/
structure ScanRead (i : Nat) (counting : Bool) (code : List UInt8)
    (pos : Nat) (s out : State) : Prop where
  /-- The trace includes the actual call, reader instructions and RET. -/
  path : CheckedTrace permissions s out
  /-- The reached caller link identifies the same pass. -/
  site : out.pc = coreAMD64SignatureHashBase + scanLink counting
  /-- TLS has not changed. -/
  tls : out.fsBase = s.fsBase
  /-- The nonvolatile register bindings have survived. -/
  regs : ScanRegs out.regs hashSP scriptCode transaction writerContext (word i) counting
  /-- The only writes are the child frame, link and reference slots. -/
  frame : ScanFrame s.mem out.mem
  /-- The actual memory and register outputs are the token result. -/
  result : Core.ReadResult (code.drop pos) (lockAt pos)
    (readLE out.mem (hashSP + 168) 8) (readLE out.mem (hashSP + 156) 4) (out.regs 0)

/-- The exact call and null-vector GetScriptOp return expose the same
script suffix's status, consumed cursor and opcode to the caller. -/
theorem IndexedScan.read (h : IndexedScan body i j coin hash signature counting pos s)
    (ready : ∀ {call : State}, call.mem = storeLE 8 s.mem (hashSP - 8)
        (coreAMD64SignatureHashBase + scanLink counting) →
      let code := Spend.keyHashCode hash signature
      scanArea.Entry 88 coreAMD64GetOpBase coreAMD64GetOp call.mem (lockAt pos)
        (scriptCode + word code.length) (code.drop pos) ∧
      UserSpan permissions.readable scanArea.sp 96 ∧
      UserSpan permissions.writable scanArea.sp 88 ∧
      GetOp.ParseAccess permissions scanArea (lockAt pos) (code.drop pos).length) :
    ∃ out, ScanRead j counting (Spend.keyHashCode hash signature) pos s out := by
  obtain ⟨len, small, _⟩ := h.source.inlineCode
  obtain ⟨_, call, path, pc, fs, mem, rsp, it, dst, stop, null, bx, bp, a, b, c, d⟩ :=
    scanCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 h.regs small len
      h.size (readable (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← h.site] at path
  change CheckedTrace permissions s call at path
  have area : GetOp.area call.regs = scanArea := by
    unfold GetOp.area
    rw [rsp, it, dst]
    rfl
  obtain ⟨entry, read, write, parse⟩ := ready mem
  rw [← area, ← stop] at entry
  have link : readLE call.mem (call.regs 4) 8 = coreAMD64SignatureHashBase + scanLink counting := by
    rw [rsp, mem, Scan.read_eight]
  have tls := fs.trans h.tls
  have safe : (GetOp.area call.regs).Clear 88 (call.fsBase + 40) 8 := by
    rw [area, tls]
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have ret : (GetOp.area call.regs).Clear 88 (call.regs 4) 8 := by
    rw [area, rsp]
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have access : GetOp.ReaderAccess permissions coreAMD64GetOpBase call.fsBase call.regs
      (lockAt pos) ((Spend.keyHashCode hash signature).drop pos).length :=
    ⟨h.source.reader.2, readable (by rw [tls]; decide), by rw [area]; exact read,
      by rw [area]; exact write, by rw [area]; exact parse⟩
  have reached := GetOp.checked_getScriptOp (f := call.flags) entry safe ret access
    (by rw [link]; cases counting <;> decide) null
  obtain ⟨_, out, run, _, step, site, seg, regs, same, result⟩ := id reached
  change call.pc = coreAMD64GetOpBase at pc
  rw [← pc] at run
  rw [link] at site
  rw [area, mem] at same
  rw [it, dst] at result
  obtain ⟨top, rbx, rbp, r12, r13, r14, r15⟩ := regs
  rw [rsp, BitVec.sub_add_cancel] at top
  obtain ⟨_, opcode, cursor, index, txPtr, low, high⟩ := h.regs
  exact ⟨out, path.trans (run.tail step), site, seg.trans fs,
    ⟨top, rbp.trans (bp.trans opcode), r12.trans (a.trans cursor), r14.trans (c.trans index),
      r15.trans (d.trans txPtr), rbx.trans (bx.trans low), r13.trans (b.trans high)⟩,
    ScanFrame.ofPreserved same, result⟩

/-- The exact call and null-vector GetScriptOp return expose the same
script suffix's status, consumed cursor and opcode to the caller. -/
theorem ScanAt.read (h : ScanAt body i coin hash signature counting pos s) :
    ∃ out, ScanRead i counting (Spend.keyHashCode hash signature) pos s out :=
  h.indexed.read (fun {_} mem => h.entry mem)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
