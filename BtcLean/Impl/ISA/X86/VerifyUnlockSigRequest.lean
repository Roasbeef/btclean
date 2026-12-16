import BtcLean.Impl.ISA.X86.VerifyUnlockSigMalloc

/-!
  # The matching signature's external allocation site

    The helper reads the direct count from the actual header, including
  the extra bytes for PUSHDATA1 and PUSHDATA2. Only the branch that
  outgrows inline storage goes through the nested allocator link.

  Checked claims:
  * The helper reaches the resolved malloc target with a clear DF.
  * The direct header and caller's link lie above both local frames.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- The helper's stack pointer after reserving its 40-byte local frame. -/
def resizeSP : Word := builderSP - 48

/-- The active call is the checked direct-to-indirect branch, including
the actual transfer to the resolved target. -/
structure ResizeEntry (signature : List UInt8) (stub atPLT : State) : Prop where
  /-- The saved size is the length of the canonical header. -/
  request : AtMalloc permissions resizeSP (Spend.signatureHeader signature).length
    (Spend.signatureCapacity (Script.pushEncoding signature).length) stub atPLT
  /-- The checked linked jump dereferences the installed malloc slot. -/
  jumped : CheckedTrace permissions atPLT { atPLT with pc := mallocPC }
  /-- The incoming stack and direction flag obey the SysV entry contract. -/
  abi : (atPLT.regs 4).toNat % 16 = 8 ∧ atPLT.directionFlag = false
  /-- The physical link remains readable and canonical. -/
  link : UserSpan permissions.readable (atPLT.regs 4) 8 ∧
    readLE atPLT.mem (atPLT.regs 4) 8 = coreAMD64PrevectorChangeBase + 128 ∧
    (coreAMD64PrevectorChangeBase + 128).toNat < 2 ^ 47

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A signature longer than 27 bytes requests the exact growth capacity
after preserving the old size, guard and the original arguments. -/
theorem PayloadCall.requestMalloc
    (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ atPLT, ResizeEntry signature stub atPLT := by
  have request := call.request
  dsimp only at request
  rw [ite_eq_right (by omega)] at request
  obtain ⟨pc, _, _, obj, amount⟩ := request
  have prior : Scan.Framed y.mem stub.mem (builderSP - 8) 8 := by
    rw [call.mem, cap.mem]
    exact fun _ _ gap => gap.read_store _ _
  have loaded := h.source.after (heap := stub.mem) fun a n ext =>
    prior _ _ (ext.2.storeField 3792 8 (by decide))
  have need := Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).2 large)
    (Spend.signatureTotal limit)
  have count : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  obtain ⟨atPLT, req⟩ := resizeRequest (sp := resizeSP) (loaded.resizeCode size)
    (executable (by decide) (by decide +kernel)) pc call.top
    (writable (by decide) (by decide)) (writable (by decide) (by decide)) amount
    (by omega) need.2.1 count
    (by rw [obj, prior _ _ (separate (by decide) (by decide) (by decide))]; exact h.ready.header.1)
    (by rw [obj]; exact readable (by decide))
    (by rw [call.tls]; exact readable (by decide))
    (by rw [obj]; exact separate (by decide) (by decide) (by decide))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
  have source : Source hash atPLT.mem := loaded.after fun a n ext =>
    req.frame _ _ (ext.2.storeField 3744 48 (by decide))
  obtain ⟨code, slot⟩ := source.malloc size
  have jump := mallocArrives (r := atPLT.regs) (f := atPLT.flags) (fs := atPLT.fsBase)
    code (executable (by decide) (by decide +kernel)) (readable (by decide)) slot (by decide)
  rw [← req.pc] at jump
  refine ⟨atPLT, req, jump, ⟨?_, req.path.direction.trans (call.savedLink h cap).1⟩, ?_⟩
  · rw [req.top]; decide
  rw [req.top, req.mem, resizeFrame, Scan.read_eight]
  exact ⟨readable (by decide), rfl, by decide⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
