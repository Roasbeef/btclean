import BtcLean.Impl.ISA.X86.EngineWitnessFindFinal

/-!
  # The last x86-64 deletion branch

  Checked claims:
  * On a deletion the terminal move preserves the full prefix.
  * Both paths reach their real result loads with the same caller frame.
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

variable {link src : Word}

/-- With a match the caller appends the empty suffix to the
actual prefix and recovers all three saved result words. -/
theorem FindLast.publish (state : FindLast h bytes output true s)
    (path : CheckedTrace permissions s t) (pc : t.pc = btcdAMD64FindAndDeleteBase + 552)
    (same : t.mem = s.mem)
    (caller : t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0) :
    ∃ u, FindTrace s u ∧ FindFrame s.mem u.mem ∧
      u.pc = btcdAMD64FindAndDeleteBase + 703 ∧
      (u.regs 4 = findSP + 8 ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
        u.regs 46 = 0 ∧ u.regs 47 = 0) ∧
      (readLE u.mem (findSP + 112) 8 = deletedPtr ∧
        readLE u.mem (findSP + 88) 8 = word output.length ∧
        readLE u.mem (findSP + 96) 8 = 25 ∧
        ∀ i (hi : i < output.length), u.mem (deletedPtr + word i) = output[i].toBitVec) := by
  obtain ⟨v, call, site, top, bp, g, lo, hi, dst, src, n, saved⟩ :=
    state.tail path pc same caller
  have locals : Framed s.mem v.mem (findSP - 8) 128 := by rw [saved]; exact findFinal_frame
  have link : readLE v.mem findSP 8 = btcdAMD64FindAndDeleteBase + 703 := by
    rw [saved, findFinal, readLE_store64]
  have view := state.view.after (.locals locals)
  have stored : ∀ i (hi : i < output.length),
      v.mem (deletedPtr + word i) = output[i].toBitVec := by
    intro i hi
    exact (locals.byte (separate (by decide) (by decide) (by decide))
      (hi.trans_le state.room)).trans (state.stored i hi)
  obtain ⟨u, step, next, sp, rp, go, low, high, frame, result⟩ :=
    view.append (cut := 25) (idx := 25) site link (.inr rfl) ⟨top, bp, g, lo, hi⟩
      dst src n (by decide) state.room (by decide) stored
  refine ⟨u, (FindTrace.checked call).tail (.inr step),
    (FindFrame.locals locals).trans (.output frame), next, ⟨sp, rp, go, low, high⟩, ?_⟩
  rw [saved] at frame
  obtain ⟨ptr, len, cap⟩ := findFinal_read frame
  refine ⟨ptr, len, cap, ?_⟩
  simpa [findChunk] using result

/-- The flag selects the exact result epilogue, invoking the final
zero-size move only on the match branch. -/
theorem FindLast.exit (state : FindLast h bytes output changed s) :
    ∃ u, FindTrace s u ∧ FindFrame s.mem u.mem ∧
      u.pc = btcdAMD64FindAndDeleteBase + (if changed then 703 else 724) ∧
      (u.regs 4 = findSP + 8 ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
        u.regs 46 = 0 ∧ u.regs 47 = 0) ∧
      (changed = true → readLE u.mem (findSP + 112) 8 = deletedPtr ∧
        readLE u.mem (findSP + 88) 8 = word output.length ∧
        readLE u.mem (findSP + 96) 8 = 25 ∧
        ∀ i (hi : i < output.length), u.mem (deletedPtr + word i) = output[i].toBitVec) := by
  have code := state.view.code.code 3 rfl
  obtain ⟨_, t, path, pc, mem, top, bp, g, lo, hi, _⟩ :=
    findDone (fs := s.fsBase) (f := s.flags) code.1 code.2.1
      (readable (by decide)) state.caller.1 state.saved.1
  rw [← state.pc] at path
  have caller : t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0 :=
    ⟨top, bp.trans state.caller.2.1, g.trans state.caller.2.2.1,
      lo.trans state.caller.2.2.2.1, hi.trans state.caller.2.2.2.2⟩
  cases changed
  · exact ⟨t, FindTrace.checked path, by rw [mem]; exact fun _ _ _ _ => rfl,
      pc, caller, by simp⟩
  obtain ⟨u, step, frame, addr, saved, fields⟩ := state.publish path pc mem caller
  exact ⟨u, step, frame, addr, saved, fun _ => fields⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
