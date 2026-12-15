import BtcLean.Impl.ISA.RV64.EngineWitnessFindCompare

/-!
  # The two comparison outcomes in RV64 findAndDelete

  Checked claims:
  * Insufficient remaining length and an unequal comparison
    return to the opcode reader with the cursor unchanged.
  * The only match sets the bit and advances to offset 23.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

/-- A miss retains the cursor. The only possible matching push
is the original hash at offset two, occupying 21 bytes. -/
def FindDecision (h bytes : List UInt8) (idx : Nat) (t : State) : Prop :=
  (¬(idx = 2 ∧ bytes = h) ∧ t.pc = btcdRV64FindAndDeleteBase + 312 ∧
    t.regs 6 = 25 ∧ t.regs 7 = word idx) ∨
  ((idx = 2 ∧ bytes = h) ∧ t.pc = btcdRV64FindAndDeleteBase + 230 ∧
    t.regs 5 = word (Script.pushEncoding bytes).length ∧ t.regs 6 = 25 ∧
    t.regs 7 = word 23 ∧ t.regs 8 = 1)

/-- A fitting pattern uses the actual runtime result. The short
remaining-script path is already a miss from the size bound. -/
theorem FindView.decision (view : FindView h bytes s.mem)
    (saved : FindLocals idx len changed s.mem)
    (pc : s.pc = btcdRV64FindAndDeleteBase +
      (if idx + (Script.pushEncoding bytes).length ≤ 25 then 252 else 312))
    (caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000)
    (width : s.regs 5 = word (Script.pushEncoding bytes).length) (size : s.regs 6 = 25)
    (index : s.regs 7 = word idx) (cursor : idx ∈ [0, 1, 2, 23, 24, 25]) :
    ∃ t, CheckedTrace permissions s t ∧ t.regs 2 = findSP ∧ t.regs 27 = 0x6000 ∧
      t.mem = s.mem ∧ FindDecision h bytes idx t := by
  by_cases fit : idx + (Script.pushEncoding bytes).length ≤ 25
  · rw [ite_eq_left fit] at pc
    obtain ⟨u, trace, back, top, thread, mem, flag, eq⟩ :=
      view.compare pc caller width index cursor fit
    obtain ⟨_, _, _, lenAt, _, _, n⟩ := view.slots
    have code := view.code 4 rfl
    obtain ⟨t, path, stack, g, same, orig, branch⟩ :=
      findCompared (m := u.mem) (by rw [mem]; exact code.1) code.2.1
        (readable (by decide)) (by decide) top (mem.symm ▸ n) (mem.symm ▸ lenAt)
        (mem.symm ▸ saved.2.2.2.1) flag
    rw [← back] at path
    refine ⟨t, trace.trans path, stack, g.trans thread, same.trans mem, ?_⟩
    rcases branch with ⟨no, site, stay⟩ | ⟨yes, site, total, advance, bit⟩
    · exact .inl ⟨mt eq.mpr (by rw [no]; decide), site, orig, stay⟩
    obtain ⟨atTwo, hit⟩ := eq.mp yes
    refine .inr ⟨⟨atTwo, hit⟩, site, total, orig, ?_, bit⟩
    have width21 : (Script.pushEncoding bytes).length = 21 := by
      rw [signaturePush_length view.limit, hit, view.size]
      decide
    rwa [atTwo, width21] at advance
  rw [ite_eq_right fit] at pc
  exact ⟨s, .refl, caller.1, caller.2, rfl,
    .inl ⟨fun hit => fit (((view.matchesAt cursor).mpr hit).1), pc, size, index⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
