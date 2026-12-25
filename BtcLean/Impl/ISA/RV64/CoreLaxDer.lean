import BtcLean.Impl.ISA.Core.SecpCompact
import BtcLean.Impl.ISA.RV64.CoreLaxCopy
import BtcLean.Impl.ISA.RV64.CoreLaxFrame
import BtcLean.Impl.ISA.RV64.CoreLaxHeaders
import BtcLean.Impl.ISA.RV64.CoreLaxScan
import BtcLean.Impl.ISA.RV64.CoreNested
import BtcLean.Impl.ISA.RV64.CoreSecpCall
import BtcLean.Impl.ISA.RV64.CoreSecpHeld
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The calls of the lax DER parser on RV64

  The parser reads two integers of a signature and converts them with the
  compact parser of libsecp256k1.

  Checked claims:
  * Every call changes only the result object and the parser's stack.
  * The epilogue returns the reference answer to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)
open X86 (Slots Slots.changes)
open X86.Eval.PubKey (FieldAt)

/-- What the parser returns for the signature `body`. -/
def LaxAnswer (sig : Nat → Nat → Vector UInt8 64) (body : List UInt8) (obj : Word) (v : State) :
    Prop :=
  match Der.parseLax body with
  | none => v.regs 10 = 0
  | some (a, b) => v.regs 10 = 1 ∧ ShaReply.argument v.mem obj 64 = (sig a b).toList

/-- The parser's frame with the stack below it. -/
def laxRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 49152, 49152 + 160)

/-- The same range without the saved registers. -/
def laxLow (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 49152, 49152 + 72)

/-- The registers that stay fixed between the prologue and the epilogue. -/
def laxFixed (g : Nat → Word) (sp obj cell : Word) : Nat → Word
  | 2 => sp
  | 18 => obj
  | 19 => cell
  | 20 => coreRV64SecpContextSlotBase
  | 21 => sp + 8#64
  | j => g j

/-- Each of these registers holds its fixed value. -/
def LaxHold (g : Nat → Word) (sp obj cell : Word) (r : Nat → Word) : Prop :=
  ∀ j ∈ [2, 3, 4, 18, 19, 20, 21, 24, 25, 26, 27], r j = laxFixed g sp obj cell j

/-- The fixed facts of one call of the parser. -/
structure LaxJob (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell sp obj back : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) : Prop where
  /-- The program. -/
  ses : Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The frame. -/
  frame : StackFrame S 49152 160 sp
  /-- The result object lies on the stack. -/
  objStack : Part (obj, 64) S
  /-- It does not lie in the frame. -/
  objAway : Apart (laxRange sp) (obj, 64)
  /-- The return address. -/
  even : back.toNat % 2 = 0

/-- What the memory satisfies while the parser runs. -/
structure LaxMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (mine : List (Word × Nat))
    (k : Nat) (start : Memory) (sp obj guard back : Word) (g : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  work : HeapWork H S base m mine k
  /-- The saved registers. -/
  saved : Slots m sp (laxSaved g guard back)
  /-- The bound on the changes. -/
  trail : Changes [laxRange sp, (obj, 64)] start m

/-- How the caller goes on. -/
def LaxNext (p : Permissions) (lib : Library) (sp obj back : Word) (g : Nat → Word)
    (sig : Nat → Nat → Vector UInt8 64) (body : List UInt8) (start : Memory)
    (post : State → Prop) : Prop :=
  ∀ v, CallSite (sp + 160#64) g back v → Changes [laxRange sp, (obj, 64)] start v.mem →
    LaxAnswer sig body obj v → Served p lib post v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {mine rs : List (Word × Nat)} {k : Nat}
  {cell sp obj back site guard : Word} {g q : Nat → Word} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64} {body : List UInt8}

/-- A slot of the parser's frame. -/
theorem laxRange_slot (o : Word) (n : Nat) (fit : (o + 49152#64).toNat + n ≤ 49152 + 160) :
    Part (sp + o, n) (laxRange sp) := frame_part (depth := 49152) (size := 160) o n fit

/-- A slot below the saved registers. -/
theorem laxLow_slot (o : Word) (n : Nat) (fit : (o + 49152#64).toNat + n ≤ 49152 + 72) :
    Part (sp + o, n) (laxLow sp) := frame_part (depth := 49152) (size := 72) o n fit

/-- The lower part belongs to the frame. -/
theorem laxLow_range : Part (laxLow sp) (laxRange sp) := .head (by decide)

/-- Changes of the pair, the lower stack and the result object. -/
theorem LaxMemory.step (h : LaxMemory H S base mine k start sp obj guard back g m)
    (job : LaxJob p H lib S base cell sp obj back encode sig) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r (laxLow sp) ∨ Part r (obj, 64)) :
    LaxMemory H S base mine k start sp obj guard back g heap := by
  have slot : Part (sp + 72#64, 88) (laxRange sp) := laxRange_slot _ _ (by decide)
  have apart : Apart (laxLow sp) (sp + 72#64, 88) := by
    have := Apart.behind (a := sp - 49152#64) (n := 88) (k := 49152 + 72) 49224#64 (by decide)
      (by decide)
    rw [show sp - 49152#64 + 49224#64 = sp + 72#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
    exact this.symm
  refine ⟨h.work.changes keep fun r mem => ⟨S, List.mem_cons_self, (inside r mem).elim
      (fun part => (part.trans laxLow_range).trans job.frame.inside) (·.trans job.objStack)⟩,
    h.saved.changes keep (lo := 72) (n := 88)
      (Clear.apart (r := (sp + 72#64, 88)) fun r mem => (inside r mem).elim (apart.mono ·)
        fun part => (job.objAway.symm.mono part).mono_right slot) (by simp [laxSaved]),
    h.trail.trans (keep.parts fun r mem => ?_)⟩
  exact (inside r mem).elim (fun part => ⟨_, List.mem_cons_self, part.trans laxLow_range⟩)
    fun part => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, part⟩

/-- One call of the compact parser. -/
theorem LaxJob.compact (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj guard back g m)
    (call : Calling sp q m coreRV64SecpParseCompactBase site u) (even : site.toNat % 2 = 0)
    (a0 : u.regs 10 = coreRV64SecpContextBase) (a1 : u.regs 11 = obj)
    (a2 : u.regs 12 = sp + 8#64)
    (next : ∀ v code, CallSite sp q site v →
      LaxMemory H S base mine k start sp obj guard back g v.mem →
      ShaReply.argument v.mem (sp + 8#64) 64 = ShaReply.argument m (sp + 8#64) 64 →
      v.regs 10 = word code → CompactResult sig (ShaReply.argument m (sp + 8#64) 64) code
        (ShaReply.argument v.mem obj 64) → Served p lib post v) : Served p lib post u := by
  have ks := job.held.session job.ses h.work
  have room := job.frame.room job.ses
  have pairPart : Part (sp + 8#64, 64) (laxRange sp) := laxRange_slot _ _ (by decide)
  have callPart : Part (sp + 18446744073709502464#64, 49152) (laxLow sp) :=
    laxLow_slot _ _ (by decide)
  have pairAway : Apart (sp + 18446744073709502464#64, 49152) (sp + 8#64, 64) :=
    SlotsApart.spots (r := (18446744073709502464#64, 49152)) (s := (8#64, 64)) (by decide)
  refine call.secp (k := .compact) job.cover (call.mem ▸ ks.secp) room (by decide) even a0 ?_
    fun v back2 effect => ?_
  · simp only [SecpService.needs, a1, a2]
    exact ⟨(ks.stack job.objStack).2,
      call.clearOfCall ((job.objAway.mono laxLow_range).mono callPart),
      (ks.stack (pairPart.trans job.frame.inside)).1, call.clearOfCall pairAway,
      (job.objAway.mono pairPart).symm.reads⟩
  · obtain ⟨keep, code, status, result⟩ := effect
    rw [call.secpScratch, a1, call.mem] at keep
    rw [a1, a2, call.mem] at result
    have h2 := h.step job keep fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl callPart
      · exact .inr .refl
    refine next v code back2 h2 (keep.argument (Clear.apart (r := (sp + 8#64, 64)) fun r mem => ?_))
      status result
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact pairAway
    · exact (job.objAway.mono pairPart).symm

/-- The epilogue with the complete record. -/
theorem LaxJob.done (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj (readLE base cell 8) back g u.mem)
    (pc : u.pc = laxRule + 98) (hold : LaxHold g sp obj cell u.regs)
    (answer : LaxAnswer sig body obj u)
    (next : LaxNext p lib sp obj back g sig body start post) : Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨v, path, site, mem, same⟩ := laxLeave (job.ses.code h.work) (job.frame.room job.ses)
    (hold 2 (by simp)) ((job.held.session job.ses h.work).frame job.frame) (hold 19 (by simp))
    h.saved job.even fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold _ (by simp)
  refine .code path (next v site (mem ▸ h.trail) ?_)
  unfold LaxAnswer at answer ⊢
  rw [mem, same]
  exact answer

/-- The bytes of a cleared pair. -/
theorem cleared_zero (m : Memory) (a : Word) :
    ShaReply.argument (X86.Eval.PubKey.cleared m a) a 64 = Core.SecpParse.zero :=
  ShaReply.reads rfl (by decide) (X86.Eval.PubKey.cleared_bytes m a)

/-- Zeros give the represented pair of zeros. -/
private theorem compact_zeros {code : Nat} {output : List UInt8}
    (h : CompactResult sig Core.SecpParse.zero code output) :
    code = 1 ∧ output = (sig 0 0).toList := by
  have lo : natOfBytes (Core.SecpParse.zero.take 32) = 0 := by decide +kernel
  have hi : natOfBytes (Core.SecpParse.zero.drop 32) = 0 := by decide +kernel
  have pos : 0 < groupOrder := by decide
  obtain ⟨-, rfl, rfl⟩ := h
  simp [compactOutput, compactCode, lo, hi, pos]

/-- The path with a cleared pair. -/
theorem LaxJob.zero (job : LaxJob p H lib S base cell sp obj back encode sig)
    (h : LaxMemory H S base mine k start sp obj (readLE base cell 8) back g u.mem)
    (hold : LaxHold g sp obj cell u.regs)
    (path : u.pc = laxRule + 350 ∨ (u.pc = laxRule + 550 ∧ u.regs 8 = 1) ∨
      (u.pc = laxRule + 564 ∧ u.regs 10 = 0)) (parsed : Der.parseLax body = some (0, 0))
    (next : LaxNext p lib sp obj back g sig body start post) : Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  have ks := job.held.session job.ses h.work
  obtain ⟨u1, path1, call1, a0, a1, a2⟩ := laxReset ks.linked (job.frame.room job.ses)
    (hold 2 (by simp)) (hold 21 (by simp)) (hold 18 (by simp)) (hold 20 (by simp)) ks.secp path
  have clear : Changes (spots sp [(8, 64)]) m0 (X86.Eval.PubKey.cleared m0 (sp + 8#64)) := by
    unfold X86.Eval.PubKey.cleared
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  have h1 := h.step job clear fun r mem => by
    obtain rfl : r = (sp + 8, 64) := by simpa [spots] using mem
    exact .inl (laxLow_slot _ _ (by decide))
  refine .code path1 (job.compact h1 call1 (by decide) a0 a1 a2 fun u2 code site2 h2 _ status
    reply => ?_)
  rw [cleared_zero] at reply
  obtain ⟨-, object⟩ := compact_zeros reply
  obtain ⟨pc2, r2, m2⟩ := u2
  obtain ⟨pc3, top3, kept3⟩ := site2
  dsimp only at *
  obtain ⟨u3, path3, pc4, mem4, kept4, one⟩ :=
    laxFinish (r := r2) (job.ses.code h2.work) (.inl pc3)
  refine .code path3 (job.done (mem4 ▸ h2) pc4 (fun j mem => ?_) ?_ next)
  · refine Eq.trans ?_ (hold j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | mem
    · exact (kept4 2 (by simp)).trans (top3.trans (hold 2 (by simp)).symm)
    · have own : j ∈ CoreSha.saved := by
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact (kept4 j (List.mem_cons_of_mem _ own)).trans (kept3 j own)
  · unfold LaxAnswer
    rw [parsed]
    exact ⟨one, by rw [mem4]; exact object⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
