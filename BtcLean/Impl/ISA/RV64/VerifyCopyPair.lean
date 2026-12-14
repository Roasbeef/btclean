import BtcLean.Impl.ISA.RV64.VerifyCopyResponse

/-!
  # Reaching the RV64 P2SH payload allocation from VerifyScript

  The first script creates the number, then the verifier asks for
  another vector header. The allocator returns through the same
  response function as in the first interpreter.

  Checked claims:
  * With P2SH enabled, after the two initialization fills and
    three allocations, the next request is for one byte.
  * The original number and the cleared destination header are
    present at that request. No payload response is assumed.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}

/-- A reached request for a 24-byte saved vector yields fresh
storage. The allocator may use the retired interpreter frame
for saves but cannot return storage in it. -/
def CopyVectorRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ s t buf fresh call,
    Memset.Via p fn response [sp + 217, sp + 258]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p fresh →
    CheckedTrace p t call → call.pc = bias + coreRV64OperatorNewBase →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size →
    call.regs 2 = sp → sp.toNat % 16 = 0 →
    call.regs 1 = bias + coreRV64VerifyScriptBase + 748 → call.regs 10 = 24 →
    ∃ back, response call = some back ∧
      GetOp.Resumes (betweenCalls (sourceLive live buf fresh) sp) call back ∧
      StackMove.Allocation (sourceLive live buf fresh) p (back.regs 10)

/-- For a numeric input with P2SH enabled the linked verifier
allocates the saved vector, clears its first header and reaches
the one-byte request with the original item intact. -/
theorem reachCopyPayload {input : TxIn}
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (frame : Span live sp 720)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (onFlag : r 13 &&& 1 = 1)
    (heap : UnlockHeap p live fn response bias sp low guard r m)
    (copy : CopyVectorRuntime p live response bias fn sp low r m) :
    ∃ s t u buf fresh dst,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
        sp 24 dst t u ∧ StackMove.Allocation (sourceLive live buf fresh) p dst ∧
      CopyPayloadRequest p live bias sp low guard canary r m n buf fresh dst u := by
  obtain ⟨s, t, buf, fresh, path, first, run, done, start, call, trace, ask⟩ :=
    reachCopyNumber sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read frame num body onFlag heap
  have ⟨_, _, _, byte, item, _⟩ := done
  have ⟨target, image, ex, link, size, args, _⟩ := ask
  obtain ⟨back, reply, resume, alloc⟩ :=
    copy s t buf fresh call path run byte item trace target image ex args.1 frames.2.2.1 link size
  obtain ⟨u, more, pending⟩ :=
    copyPayloadNumber num frame pos bound loaded frames body byte item ask resume alloc
  exact ⟨s, t, u, buf, fresh, _, path, first, run, done, start,
    ⟨call, back, trace, target, image, ex, args.1, link, size, reply, resume, rfl, more⟩,
    alloc, pending⟩

end BtcLean.Impl.ISA.RV64.Verify
