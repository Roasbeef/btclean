import BtcLean.Impl.ISA.RV64.VerifyCopyNumberSaved
import BtcLean.Impl.ISA.RV64.VerifyPassNumber

/-!
  # The locking script entry with a saved P2SH stack

  Checked claims:
  * The two initialization fills preserve both allocations in each
    stack, the selected witness and all protected external reads.
  * The second interpreter receives the original stack and the
    locking script at its linked entry.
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



/-- The two stack headers and their single encoded numbers occupy
the original and saved locations. -/
def SavedNumber (sp buf fresh dst ptr : Word) (n : Nat) (m : Memory) : Prop :=
  Output.Header m (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  Output.Header m (sp + 80) dst (dst + 24) (dst + 24) ∧
  Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Output.Holds m dst ptr (ptr + 1) (Script.ScriptNum.encode n)

/-- Each allocation lies outside the caller, interpreter and
status word when these ranges were live at allocation. -/
theorem numberOutside {outer : Word → Prop}
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (includeLive : ∀ x, live x → outer x)
    (alloc : Heap.Fresh outer p.readable p.writable 0 0 a k) : Outside sp (r 15) a k :=
  ⟨alloc.1.apart (frame.mono includeLive), alloc.1.apart (num.reserved.frame.mono includeLive),
    fun nz => alloc.1.apart ((num.reserved.status nz).1.mono includeLive)⟩

/-- The two calls that prepare the locking script preserve both
copies of the number and their vector headers. -/
theorem passSavedNumber
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (ctx : Context p m bias sp (r 15) fn)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (runtime : Memset.Runtime p fn response)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (start : Copied live bias sp low guard canary r m n buf fresh dst ptr s) :
    ∃ u, Memset.Via p fn response [sp + 345, sp + 386] s u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 1 ∧ Saved u.mem sp canary r ∧
      SavedNumber sp buf fresh dst ptr n u.mem ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  obtain ⟨pc, regs, mem⟩ := s
  obtain ⟨address, args, chosen, active, flag, saved, main, shadow, original, copied, keep⟩ := start
  dsimp only at address args chosen active flag saved main shadow original copied keep
  subst pc
  have current := ctx.protectedReads body stub slot keep
  have small : DisjointRead sp 600 (bias + coreRV64VerifyScriptBase) part.size :=
    fun i hi => le_trans (by decide : 600 ≤ 720) (current.safe.1 i hi)
  obtain ⟨t, req, fill, pointer, w1, b1, first, middle, intact⟩ :=
    requestPk current.text small current.write current.words args saved active current.exec
  obtain ⟨u, path, next, w2, b2, last, headers, saves⟩ :=
    preparePkKeeping (current.after first) runtime fill pointer intact
  have effect := first.trans last
  have words := middle.trans headers
  have front := numberOutside num frame (fun _ h => h) byte
  have elem := numberOutside num frame (fun _ h => .inl h) item
  have rear := numberOutside num frame (fun _ h => .inl (.inl h)) vec
  have data := numberOutside num frame (fun _ h => .inl (.inl (.inl h))) alloc
  refine ⟨u, Memset.Via.prepend req path, next, w2.trans (w1.trans chosen),
    b2.trans (b1.trans flag), saves, ⟨?_, ?_, effect.number elem front pos bound original,
      effect.number rear data pos bound copied⟩,
    fun a k h => (effect a k h.2.2).trans (keep a k h)⟩
  · simp only [Output.Header, BitVec.add_assoc] at main ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using main
  · simp only [Output.Header, BitVec.add_assoc] at shadow ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using shadow

end BtcLean.Impl.ISA.RV64.Verify
