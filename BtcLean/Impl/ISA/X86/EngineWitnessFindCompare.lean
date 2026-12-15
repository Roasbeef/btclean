import BtcLean.Impl.ISA.X86.EngineWitnessFindResume
import BtcLean.Impl.ISA.X86.ExecuteFindCompared

/-!
  # The x86-64 comparison of two live script ranges

  Checked claims:
  * Every fitting pattern reaches the checked short comparator.
    Its actual AL result is one exactly at offset two with an
    identical full signature and commitment.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

/-- The short x86-64 comparator may read eight bytes when the
requested span is shorter. The worst permitted start is 24. -/
theorem findRead (bound : idx < 25) (fit : idx + n ≤ 25) :
    (0x9000 + word idx ≠ patternPtr) ∧
    ((0x9000 + word idx) <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat ∧
    (patternPtr <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat ∧
    UserSpan permissions.readable (0x9000 + word idx) (max 8 n) ∧
    UserSpan permissions.readable patternPtr (max 8 n) := by
  have ends : ∀ i : Fin 25, 0x9000 + word i.val ≠ patternPtr ∧
      ((0x9000 + word i.val) <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat := by decide +kernel
  have read : UserSpan permissions.readable 0x9000 32 := readable (by decide)
  have push : UserSpan permissions.readable patternPtr 25 := readable (by decide)
  obtain ⟨diff, forward⟩ := ends ⟨idx, bound⟩
  exact ⟨diff, forward, by decide, read.field idx _ (by omega),
    by simpa using push.field 0 (max 8 n) (by omega)⟩

/-- AL reflects the checked comparison between the cursor and
the beginning of the computed full signature push. -/
theorem FindView.compare (view : FindView h bytes s.mem)
    (pc : s.pc = btcdAMD64FindAndDeleteBase + 386)
    (caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0)
    (width : s.regs 2 = word (Script.pushEncoding bytes).length)
    (pos : s.regs 7 = word idx) (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (fit : idx + (Script.pushEncoding bytes).length ≤ 25) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdAMD64FindAndDeleteBase + 466 ∧
      u.regs 4 = findSP + 8 ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
      Framed s.mem u.mem (findSP - 8) 24 ∧
      ((u.regs 0).truncate 8 = 0 ∨ (u.regs 0).truncate 8 = 1) ∧
      ((u.regs 0).truncate 8 = 1 ↔ idx = 2 ∧ bytes = h) := by
  have positive : 0 < (Script.pushEncoding bytes).length := by
    rw [signaturePush_length view.limit]
    split_ifs <;> omega
  have image := view.code.code 3 rfl
  obtain ⟨_, v, call, target, mem, top, bp, thread, lo, hi, _, src, pat, count⟩ :=
    findCompare (fs := s.fsBase) (f := s.flags) image.1 image.2.1 (readable (by decide))
      (writable (by decide) (by decide)) caller.1 width pos view.slots.2.2.2.2.1
      view.slots.2.2.2.2.2.2.1 view.slots.2.2.2.2.2.2.2.1 positive fit
  rw [← pc] at call
  have frame : Framed s.mem v.mem (findSP - 8) 24 := by
    intro a k gap
    rw [mem]
    exact (gap.storeField 8 8 (by decide)).read_store _ _
  have kept : FindFrame s.mem v.mem := FindFrame.locals fun a k gap =>
    frame a k (by simpa using gap.storeField 0 24 (by decide))
  have now := view.after kept
  have jump := now.equal.compare
  have body := now.equal.body
  have link : readLE v.mem (v.regs 4) 8 = btcdAMD64FindAndDeleteBase + 466 := by
    rw [top, mem, readLE_store64]
  obtain ⟨diff, forward, right, lhs, rhs⟩ := findRead (by omega) fit
  obtain ⟨before, u, path, _, ret, back, sp, base, g, _, low, high, same, agrees, bit⟩ :=
    smallMemEqual (fs := v.fsBase) (f := v.flags) jump.1 jump.2.1 body.1 body.2.1
      diff src pat count positive (by omega) (fun _ => ⟨forward, right⟩) lhs rhs
      (by rw [top]; exact readable (by decide)) (by rw [link]; decide)
  rw [← target] at path
  refine ⟨u, call.trans (path.tail ret), back.trans link, by rw [sp, top],
    base.trans (bp.trans caller.2.1), g.trans (thread.trans caller.2.2.1),
    low.trans (lo.trans caller.2.2.2.1), high.trans (hi.trans caller.2.2.2.2),
    by rw [same]; exact frame, bit, agrees.trans ?_⟩
  rw [← now.matchesAt cursor, PatternAt, and_iff_right fit]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
