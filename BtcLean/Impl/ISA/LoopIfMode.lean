import BtcLean.Impl.ISA.LoopCounted
import BtcLean.Impl.ISA.LoopIf

/-!
  # The rule of the script for OP_IF and OP_NOTIF

  Both opcodes take a Boolean value off the main stack with popIfBool. In a
  tapscript the value must be empty or the byte 1. The engine marks a tapscript
  with its witness program and the version 1. This module does not depend on the
  architecture.

  Checked claims:
  * The fields of the engine tell popIfBool the rule for the current script.
  * They keep their values when an item leaves the main stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode SigVersion)

/-- How the engine tells popIfBool whether the argument must be minimal. -/
def IfMarks (vm : Word) (heap : Memory) : Bool → Prop
  | true => readLE heap (vm + 392) 8 ≠ 0 ∧ readLE heap (vm + 384) 8 = 1
  | false => readLE heap vm 4 &&& 16384 = 0 ∧
      (readLE heap (vm + 392) 8 = 0 ∨ readLE heap (vm + 384) 8 = 0)

/-- An argument that a tapscript rejects. -/
def IfWide (strict : Bool) (bytes : List UInt8) : Prop :=
  strict = true ∧ bytes ≠ [] ∧ bytes ≠ [1]

variable {j : Job} {v : Visit} {m heap : Memory} {op : UInt8} {neg : Bool}

/-- The word of the innermost conditional is 1 if and only if the branch runs. -/
theorem condWord_one {c : Bool} {outer : List Bool} :
    condWord c outer = 1 ↔ (c :: outer).all id = true := by
  unfold condWord
  cases c <;> cases h : outer.all id <;> simp [h]

/-- The flags have no bit for the policy rule on minimal arguments. -/
theorem flags_lax (flags : Script.Flags) : Spend.flagWord flags &&& 16384 = 0 := by
  cases flags
  decide +revert +kernel

private theorem if_bytes : ∀ (i : Fin 256) (neg : Bool),
    Opcode.ofByte (UInt8.ofNat i) = .opIf neg → i.val = 99 ∨ i.val = 100 := by decide +kernel

/-- Both opcodes need the rules of the current script. -/
theorem not_bare (kind : Opcode.ofByte op = .opIf neg) : ¬Bare op := by
  have at_ := if_bytes ⟨op.toNat, op.toNat_lt⟩ neg (by rwa [UInt8.ofNat_toNat])
  dsimp only at at_
  rintro (low | eq | eq)
  · omega
  · rw [eq] at at_
    revert at_
    decide
  · rw [eq] at at_
    revert at_
    decide

/-- The engine asks for a minimal argument exactly in a tapscript. -/
theorem if_marks (h : Given j v m) (kind : Opcode.ofByte v.op = .opIf neg)
    (calm : Calm j.p j.H v.a v.I v.I j.pl.vm m heap) :
    IfMarks j.pl.vm heap (decide (j.ctx.sigVersion = .tapscript)) := by
  have wit : (j.pl.vm + word 384, 32) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have one : readLE heap (j.pl.vm + 384) 8 = readLE m (j.pl.vm + 384) 8 :=
    calm.field wit (add := 0) (by decide)
  have two : readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 :=
    calm.field wit (add := 8) (by decide)
  have mode := h.mode.kept one two
  have bare := not_bare kind
  have flags : readLE heap j.pl.vm 4 &&& 16384 = 0 := by
    have seen : Span (fun x => heap x = m x) j.pl.vm 4 := by
      have := (h.holds.engine.fixed (j.pl.vm, 128) (by simp [fixedWords])).field 0 4
        (by change 0 + 4 ≤ 128; decide)
      rw [show j.pl.vm + BitVec.ofNat 64 0 = j.pl.vm from BitVec.add_zero _] at this
      exact this.mono fun x mem => (calm.1 x mem).2
    rw [Taproot.read_kept (fun _ same => same) seen, h.holds.engine.flags]
    exact flags_lax _
  revert mode
  cases j.ctx.sigVersion with
  | base => exact fun mode => ⟨flags, .inl (mode.2.resolve_right bare)⟩
  | witnessV0 => exact fun mode => ⟨flags, .inr mode.2.2⟩
  | tapscript => exact fun mode => mode.2

/-- The removal of an item leaves the inputs and the words of the loop alone. -/
theorem if_quiet {cost : Nat} (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost
      m heap) :
    Calm j.p j.H v.a v.I v.I j.pl.vm m heap := by
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      cost m heap := spent.wider (fun r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl <;> simp [cells, openWords]) le_rfl
  have top := h.area.2.ge
  exact ⟨fun x mem => ⟨mem, (h.holds.inputs (J := v.I) h.frame top wide x mem).2⟩, fun r mem =>
    ⟨(h.holds.still r mem).after spent.grown, h.holds.quiet h.frame top wide r mem⟩⟩

end BtcLean.Impl.ISA.Loop
