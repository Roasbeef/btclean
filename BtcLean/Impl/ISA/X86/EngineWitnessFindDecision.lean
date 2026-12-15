import BtcLean.Impl.ISA.X86.EngineWitnessFindCompare

/-!
  # Both x86-64 signature match outcomes

  Checked claims:
  * The length shortcut and linked comparison meet at the same
    result test, using the measured width and saved cursor.
  * Only an exact 21-byte match advances the cut to 23.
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

/-- The actual AX low byte reflects the prefix test on either
path, preserving the saved width and positions for the next branch. -/
theorem FindView.resultAt (view : FindView h bytes s.mem)
    (saved : FindLocals idx len changed s.mem)
    (pc : s.pc = btcdAMD64FindAndDeleteBase +
      (if idx + (Script.pushEncoding bytes).length ≤ 25 then 386 else 498))
    (caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
      s.regs 46 = 0 ∧ s.regs 47 = 0)
    (width : s.regs 2 = word (Script.pushEncoding bytes).length) (size : s.regs 3 = 25)
    (pos : s.regs 7 = word idx) (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (skip : ¬idx + (Script.pushEncoding bytes).length ≤ 25 → s.regs 0 = 0) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdAMD64FindAndDeleteBase + 498 ∧
      u.regs 4 = findSP + 8 ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
      Framed s.mem u.mem (findSP - 8) 24 ∧
      u.regs 2 = word (Script.pushEncoding bytes).length ∧ u.regs 3 = 25 ∧ u.regs 7 = word idx ∧
      ((u.regs 0).truncate 8 = 0 ∨ (u.regs 0).truncate 8 = 1) ∧
      ((u.regs 0).truncate 8 = 1 ↔ idx = 2 ∧ bytes = h) := by
  by_cases fit : idx + (Script.pushEncoding bytes).length ≤ 25
  · rw [ite_eq_left fit] at pc
    obtain ⟨v, entry, site, top, bp, go, lo, hi, frame, bit, agrees⟩ :=
      view.compare pc caller width pos cursor fit
    have update := saved.keep frame
    have now := view.after (FindFrame.locals (heap := v.mem)
      fun a k gap => frame a k (by simpa using gap.storeField 0 24 (by decide)))
    have image := now.code.code 3 rfl
    obtain ⟨_, _, _, _, _, count, _, _, length⟩ := now.slots
    obtain ⟨_, u, path, back, mem, sp, base, thread, low, high, _, ax, n, total, index, _⟩ :=
      findReload (fs := v.fsBase) (f := v.flags) image.1 image.2.1
        (readable (by decide)) top length count update.2.2.2.1 update.1
    rw [← site] at path
    exact ⟨u, entry.trans path, back, sp, base.trans bp, thread.trans go, low.trans lo,
      high.trans hi, by rw [mem]; exact frame, n, total, index,
      by rw [ax]; exact bit, by rw [ax]; exact agrees⟩
  rw [ite_eq_right fit] at pc
  refine ⟨s, .refl, pc, caller.1, caller.2.1, caller.2.2.1, caller.2.2.2.1, caller.2.2.2.2,
    fun _ _ _ => rfl, width, size, pos, .inl (by rw [skip fit]; rfl), ?_⟩
  have miss : ¬(idx = 2 ∧ bytes = h) := fun hit => fit (((view.matchesAt cursor).mpr hit).1)
  rw [skip fit, iff_false_intro miss]
  decide

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
