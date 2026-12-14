import BtcLean.Impl.ISA.RV64.VerifyCopyReady

/-!
  # Saving the RV64 input stack before the locking script

  Checked claims:
  * A numeric scriptSig with P2SH enabled reaches the locking
    script setup with the original and saved stacks both holding
    the number. The calls are two zero fills and four allocations.
  * The last allocator receives size one and returns at offset 772.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}



/-- The reached one-byte call returns storage separate from the two
vector headers, the original byte and the interpreter and caller frames. -/
def CopyByteRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ s t buf fresh dst call,
    Memset.Via p fn response [sp + 217, sp + 258]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p fresh →
    ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
      (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748) sp 24 dst t call →
    StackMove.Allocation (sourceLive live buf fresh) p dst →
    call.pc = bias + coreRV64OperatorNewBase →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size →
    call.regs 2 = sp → sp.toNat % 16 = 0 →
    call.regs 1 = bias + coreRV64VerifyScriptBase + 772 → call.regs 10 = 1 →
    ∃ back, response call = some back ∧
      GetOp.Resumes (betweenCalls (vectorLive live buf fresh dst) sp) call back ∧
      Number.Allocation (vectorLive live buf fresh dst) p (back.regs 10)

/-- After up to 201 NOPs and a positive constant, the linked verifier
with P2SH enabled saves a separate copy of the resulting stack and
resumes at the common locking script setup. -/
theorem saveNumber {input : TxIn}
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
    (copy : CopyVectorRuntime p live response bias fn sp low r m)
    (payload : CopyByteRuntime p live response bias fn sp low r m) :
    ∃ s t u v buf fresh dst ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
        sp 24 dst t u ∧ StackMove.Allocation (sourceLive live buf fresh) p dst ∧
      ViaNew p (betweenCalls (vectorLive live buf fresh dst) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 772)
        sp 1 ptr u v ∧ Number.Allocation (vectorLive live buf fresh dst) p ptr ∧
      Copied live bias sp low guard canary r m n buf fresh dst ptr v := by
  obtain ⟨s, t, u, buf, fresh, dst, path, first, run, done, start, vector, vec, ask⟩ :=
    reachCopyPayload sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read frame num body onFlag heap copy
  have ⟨_, _, _, byte, item, _⟩ := done
  have ⟨target, image, ex, link, size, args, _⟩ := ask
  obtain ⟨back, reply, resume, alloc⟩ :=
    payload s t buf fresh dst u path run byte item vector vec target image ex args.1
      frames.2.2.1 link size
  obtain ⟨w, steps, endPc, held, key, main, slot, source, result⟩ :=
    finishCopyNumber num frame pos bound loaded body byte item vec ask resume alloc
  obtain ⟨v, last, copied⟩ :=
    publishCopyNumber num frame pos bound loaded frames body byte item vec alloc
      endPc held key main slot source result
  exact ⟨s, t, u, v, buf, fresh, dst, _, path, first, run, done, start, vector, vec,
    ⟨u, back, .refl, target, image, ex, args.1, link, size, reply, resume, rfl, steps.trans last⟩,
    alloc, copied⟩

end BtcLean.Impl.ISA.RV64.Verify
