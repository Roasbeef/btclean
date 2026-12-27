import BtcLean.Impl.ISA.LoopStepped
import BtcLean.Impl.ISA.X86.LoopAtDecoded
import BtcLean.Impl.ISA.X86.LoopFetch

/-!
  # The call of executeOpcode in btcd's Step on x86-64

  Checked claims:
  * Before the end of a script Step reads the next opcode and calls
    executeOpcode with its contract, for any number of items.
  * After the call Step still has its own words in the frame.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (Token)
open Stepping

set_option maxRecDepth 65536

/-- Step started at `s`, has read the opcode `t` and is at the entry of executeOpcode. -/
structure AtRun (j : Job) (w : Turn) (t : Token) (s c : State) : Prop where
  /-- The contract of executeOpcode. -/
  entry : AtDecoded j (w.fetched j 256 t) c
  /-- The return address in Step. -/
  link : readLE c.mem (w.a.sp - word 256) 8 = btcdAMD64EngineStepBase + word 331
  /-- The words that Step needs after the call. -/
  keeps : Keeps (readLE s.mem w.a.sp 8) j.pl.vm w.a.sp c.mem
  /-- The changes since the entry of Step. -/
  spent : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 s.mem c.mem
  /-- The tokenizer is behind the opcode. -/
  token : TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap (w.pos + t.byteSize) c.mem

variable {j : Job} {w : Turn} {s c o : State} {t : Token} {rest : List UInt8}

/-- Step reads the next opcode and calls executeOpcode. -/
theorem step_calls (code : ∀ I m, j.extra I m → StepCode j.p I m) (tall : 112 ≤ j.need)
    (few : j.pl.count < 2 ^ 63) (h : AtCall j w s) (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest)) :
    CheckedArrives j.p s (AtRun j w t s) := by
  have ready := h.primed
  have deep : j.need + 256 ≤ w.a.depth := ready.area.1
  have top : 16 ≤ w.a.top := ready.area.2
  have user := h.user
  refine arrives_bind (fetches h (by omega) few code lt read)
    fun q ⟨run1, yes, keeps, first, done, slice⟩ => ?_
  obtain ⟨_, _, frame1, holds1⟩ := ready.holds.between ready.frame top (next_steps first)
  have extra1 : j.extra w.I q.mem := j.steady _ _ _ _ ready.extra fun x mem => ⟨mem,
    (ready.holds.between ready.frame top (next_steps first)).1 x mem⟩
  have code1 := code _ _ extra1
  have e1 : Engine j.p w.I j.ctx j.pl q.mem := holds1.engine
  have low1 := frame1.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega) (by omega)
    rfl
  have area1 : UserSpan j.p.readable (w.a.sp - word 248) 264 :=
    user.read (low1.held.base low1.held.read)
  have hole : UserSpan j.p.writable (w.a.sp - word 248 - 8) 8 := by
    rw [under]
    exact user.write (frame1.held.low (k := 256) (n := 8) frame1.held.write (by omega) (by omega))
  refine arrives_mono (passes code1.step.2.2 code1.step.1 user run1 yes area1 keeps.2.2 e1.read
    hole) fun c ⟨enters, a0, a3, a1, a7, a6⟩ => ?_
  have mem2 : c.mem = storeLE 8 q.mem (w.a.sp - word 256) (btcdAMD64EngineStepBase + word 331) := by
    rw [enters.2, under]
  have second : GoSpent j.H w.a.sp [(w.a.sp + word 8, 8)] 0 q.mem c.mem := by
    refine .below (k := 256) (n := 8) frame1 ?_ (by omega) (by decide)
    rw [mem2]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  obtain ⟨there, token⟩ := ready.fetch (k := 256) rfl (by decide) lt read first done slice second
  have total : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 s.mem c.mem := by
    have := (next_steps first).trans (second.wider (qs := stepWords w.a.sp j.pl.vm)
      (by simp [stepWords]) le_rfl)
    simpa using this
  have field (off : Nat) : j.pl.vm + 176 + BitVec.ofNat 64 off =
      j.pl.vm + BitVec.ofNat 64 (176 + off) :=
    (BitVec.add_assoc _ _ _).trans (congrArg _ (BitVec.ofNat_add 176 off).symm)
  have opcode : readLE q.mem (j.pl.vm + 216) 8 = record btcdAMD64OpcodesBase t.opcode :=
    (congrArg (readLE q.mem · 8) (field 40)).symm.trans done.2.2.2.2.1
  have ptr := (congrArg (readLE q.mem · 8) (field 48)).symm.trans slice.1
  have size := (congrArg (readLE q.mem · 8) (field 56)).symm.trans slice.2.1
  have cap : readLE q.mem (j.pl.vm + 240) 8 =
      word (Tokenizer.sliceCapacity w.pos j.pl.cap t.opcode).toNat := by
    refine ((congrArg (readLE q.mem · 8) (field 64)).symm.trans slice.2.2).trans ?_
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have link : readLE c.mem (w.a.sp - word 256) 8 = btcdAMD64EngineStepBase + word 331 := by
    rw [mem2, Scan.read_eight]
  have kept (off : Nat) (high : off + 8 ≤ 264) :
      readLE c.mem (w.a.sp - word 248 + word off) 8 =
        readLE q.mem (w.a.sp - word 248 + word off) 8 := by
    rw [over, mem2]
    refine DisjointRead.read_store ?_ _ _
    have := Segwit.gap_disjoint (sp := w.a.sp - word 256) (b := 0) (k := 8) (c := 8 + off)
      (n := 8) (by omega) (by omega) (by omega)
    rwa [show w.a.sp - word 256 + word 0 = w.a.sp - word 256 from BitVec.add_zero _] at this
  exact {
    entry := {
      run := by
        have := enters.1
        rwa [under] at this
      canonical := by
        change (readLE c.mem (w.a.sp - word 256) 8).toNat < _
        rw [link]
        decide
      user := user
      args := ⟨a0, a3.trans opcode, a1.trans ptr, a7.trans size, a6.trans cap⟩
      decoded := there }
    link := link
    keeps := ⟨(kept 248 (by decide)).trans keeps.1, (kept 232 (by decide)).trans keeps.2.1,
      (kept 256 (by decide)).trans keeps.2.2⟩
    spent := total
    token := token }

/-- After the call Step still has its words. -/
theorem AtRun.returns (r : AtRun j w t s c) (h : AtCall j w s) {rs : List (Word × Nat)}
    {cost : Nat} (back : Back c o) (spent : GoSpent j.H (w.a.sp - word 256)
      (slots (w.a.sp - word 256) :: rs) cost c.mem o.mem)
    (clear : ∀ x, ¬w.a.Off x → Outside rs x) :
    Runs (btcdAMD64EngineStepBase + word 331) (w.a.sp - word 248) w.g o ∧
      Keeps (readLE s.mem w.a.sp 8) j.pl.vm w.a.sp o.mem := by
  have ready := h.primed
  have deep : j.need + 256 ≤ w.a.depth := ready.area.1
  have top : 16 ≤ w.a.top := ready.area.2
  obtain ⟨_, _, frame, _⟩ := ready.holds.between ready.frame top r.spent
  have kept (off : Nat) (low : 40 ≤ off) (high : off + 8 ≤ 264) :
      readLE o.mem (w.a.sp - word 248 + word off) 8 =
        readLE c.mem (w.a.sp - word 248 + word off) 8 := by
    rw [over]
    exact spent_word frame (k := 256) (by decide) (by omega) spent clear (.inr (by omega))
      (by omega)
  have keeps := r.keeps
  refine ⟨?_, (kept 248 (by decide) (by decide)).trans keeps.1,
    (kept 232 (by decide) (by decide)).trans keeps.2.1,
    (kept 256 (by decide) (by decide)).trans keeps.2.2⟩
  have four : c.regs 4 = w.a.sp - word 256 := r.entry.run.stack
  have thread : c.regs 14 = w.g := r.entry.run.thread
  unfold Back at back
  rw [four, thread, r.link] at back
  rwa [show w.a.sp - word 256 + 8 = w.a.sp - word 248 by
    rw [word, word, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl] at back

end BtcLean.Impl.ISA.X86.Loop
