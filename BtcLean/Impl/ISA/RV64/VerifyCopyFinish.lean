import BtcLean.Impl.ISA.RV64.VerifyCopyPair
import BtcLean.Impl.ISA.RV64.VerifyCopyByte

/-!
  # The two live RV64 P2SH stack elements

  Checked claims:
  * The payload response preserves the source and the caller even
    when the allocator reuses the retired interpreter frame.
  * Inline copying leaves the source and destination with the same
    encoded number in separate storage at the end of the copy loop.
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



/-- Until the next interpreter call, the original stack and the
new destination header both occupy live memory. -/
def vectorLive (live : Word → Prop) (buf fresh dst : Word) : Word → Prop :=
  withElement (sourceLive live buf fresh) dst

/-- The linked copy of a single encoded number finishes with identical
payloads and the saved destination pointer still in its caller slot. -/
theorem finishCopyNumber
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (call : CopyPayloadRequest p live bias sp low guard canary r m n buf fresh dst s)
    (reply : GetOp.Resumes (betweenCalls (vectorLive live buf fresh dst) sp) s t)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p (t.regs 10)) :
    CheckedArrives p t (fun u =>
      u.pc = bias + coreRV64VerifyScriptBase + 956 ∧ Live r sp guard u.regs ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      u.regs 26 = sp + 56 ∧ readLE u.mem (sp + 16) 8 = dst ∧
      CopySource live sp low canary r m n buf fresh u.mem ∧
      Output.Holds u.mem dst (t.regs 10) (t.regs 10 + 1) (Script.ScriptNum.encode n)) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨_, _, _, link, _, args, len, dest, stack, witness, src, stop, slot, _, original⟩ := call
  have back := reply.1.trans link
  dsimp only at back alloc ⊢
  subst pc
  have restore := reply.2.1
  have start : rs 22 = fresh := (restore 22 (by decide)).trans src
  have target : rs 21 = dst := (restore 21 (by decide)).trans dest
  have finish : rs 27 = rs 22 + 24 := by
    rw [start]
    exact (restore 27 (by decide)).trans stop
  have includeLive {a : Word} {k : Nat} (h : Span live a k) :
      Span (sourceLive live buf fresh) a k := h.mono (fun _ x => .inl (.inl x))
  have through {a : Word} {k : Nat} (h : Span (betweenCalls (sourceLive live buf fresh) sp) a k) :
      Span (betweenCalls (vectorLive live buf fresh dst) sp) a k :=
    h.mono (fun _ x => ⟨.inl x.1, x.2⟩)
  obtain ⟨mapped, ex, safe⟩ := loaded.verdictText
  have code := Protected.ofText num.number.write ex body safe
  have current := reply.2.2.mapped (through (betweenSpan (includeLive body) safe.2.1))
    (code.mapped original.2.2.2.2.2.2 mapped)
  have resumed : CopySource live sp low canary r m n buf fresh mem :=
    original.after pos bound frame num.reserved.frame byte item
      (fun _ _ h _ => reply.2.2.read (through h))
  have srcAligned : fresh.toNat % 8 = 0 := by have := item.2.2.1; omega
  have dstAligned : dst.toNat % 8 = 0 := by have := vec.2.2.1; omega
  have payload : Span (sourceLive live buf fresh) buf 1 :=
    (own live buf).mono (fun _ h => .inl h)
  have vector : Span (sourceLive live buf fresh) fresh 24 := elementSpan item
  have destSpan : Span (vectorLive live buf fresh dst) dst 24 := elementSpan vec
  have size : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
  have holds := resumed.2.2.2.2.2.1
  have endPtr : readLE mem (fresh + 8) 8 = buf + 1 := by
    have last := holds.1.2.1
    rw [size] at last
    exact last
  have originalRead : Span p.readable buf 1 := byte.1.2.1
  have source : DisjointRead (rs 21) 24 (rs 22) 24 := by rw [target, start]; exact vec.apart vector
  have sep := alloc.apart destSpan
  have gap := alloc.apart (payload.mono (fun _ h => .inl h))
  obtain ⟨u, path, reached, kept, key, ptr, filled⟩ :=
    copySingle (regs := rs) current (target.symm ▸ vec.apart (includeLive body))
      (start.symm ▸ item.1.2.1) (start.symm ▸ srcAligned) (target.symm ▸ vec.2.1)
      (target.symm ▸ dstAligned) originalRead alloc.2.1 gap source (target.symm ▸ sep)
      (args.resumed reply) ((restore 25 (by decide)).trans len) finish
      (start.symm ▸ holds.1.1) (start.symm ▸ endPtr) ex
  rw [target] at filled
  have prepared := StackCopy.prepared_frame mem dst (rs 10) 1
  have effect {a : Word} {k : Nat} (h : Span (betweenCalls (sourceLive live buf fresh) sp) a k) :
      readLE u.mem a k = readLE s.mem a k := by
    have outer := h.mono (fun _ x => x.1)
    have header := vec.apart outer
    exact (filled.read header (alloc.apart (outer.mono (fun _ x => .inl x)))).trans
      ((prepared _ _ header).trans (reply.2.2.read (through h)))
  have stored := effect ((betweenSpan (includeLive frame) (child_apart sp)).field 16 8 (by decide))
  refine ⟨u, path, reached, kept, key.trans ((restore 18 (by decide)).trans witness),
    ptr.trans ((restore 26 (by decide)).trans stack), stored.trans slot,
    original.after pos bound frame num.reserved.frame byte item (fun _ _ h _ => effect h),
    ?_, ?_⟩
  · rw [size]
    exact filled.1
  · intro i hi
    obtain ⟨_, _, copy, last⟩ := filled
    have hi' : i < 1 := size ▸ hi
    exact (last.byte sep.flip hi').trans ((copy.2 i hi').trans
      ((prepared.byte (vec.apart payload) hi').trans (holds.2 i hi)))

end BtcLean.Impl.ISA.RV64.Verify
