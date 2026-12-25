import BtcLean.Impl.ISA.LoopSeparator
import BtcLean.Impl.ISA.X86.LoopNop

/-!
  # OP_CODESEPARATOR on x86-64

  The dispatcher handles OP_CODESEPARATOR itself. It stores the position after
  the opcode, and in a tapscript also the number of the opcode.

  Checked claim: the dispatcher does what the Script rule says for this opcode,
  in every kind of script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode SigVersion)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library}

/-- The dispatcher moves the separator. -/
theorem dispatch_separator (known : ∀ I m, j.extra I m → Dispatches j.p I m) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs 171 := by
  refine dispatch_inline known (off := 2475) (by decide +kernel) fun v s op h => ?_
  have done := h.given.separate (by rw [op]; decide)
  have engine := h.given.holds.engine
  have code := (known _ _ h.given.extra).code
  have text := code.2.2
  have ex := code.1
  dsimp only at text ex
  have vm := h.args.1
  obtain ⟨next, fits⟩ : readLE s.mem (j.pl.vm + 204#64) 4 = word v.next ∧
    v.next ≤ j.ctx.script.length := h.given.next
  obtain ⟨place, before⟩ : readLE s.mem (j.pl.vm + 208#64) 4 = word v.st.opcodePosition ∧
    v.st.opcodePosition < v.next := h.given.position
  have size : j.ctx.script.length < 2 ^ 31 := engine.size.2.2
  have mode : Mode s.mem j.pl v.op j.ctx.sigVersion := h.given.mode
  have own : ∀ r ∈ cells j.pl v.conds v.room j.ctx.sigVersion,
    GoOwned j.p j.H v.a v.I r.1 r.2 s.mem := h.given.holds.owned
  have reads (o n : Nat) (le : o + n ≤ 440) := h.user.read (engine.read.field o n le)
  have w168 : UserSpan j.p.writable (j.pl.vm + 168#64) 8 :=
    h.user.write (engine.write.field 168 8 (by decide))
  have tap : readLE s.mem (j.pl.vm + 424#64) 8 = j.pl.tap := engine.tap
  obtain ⟨q, eq⟩ : ∃ q, v.a.sp - word 104 = q := ⟨_, rfl⟩
  have last (r : Nat → Word) (f : Flags) (m : Memory)
      (text : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
      (r4 : r 4 = s.regs 4) (r14 : r 14 = s.regs 14) (r46 : r 46 = s.regs 46)
      (r47 : r 47 = s.regs 47) :
      CheckedArrives j.p ⟨btcdAMD64DispatchOpcodeBase + 2510#64, r, f, m, s.fsBase⟩
        (NilAt 2514 q v.g m) := by
    x86_block text 2514
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, r4.trans (h.run.stack.trans eq),
      r14.trans h.run.thread, r46.trans h.run.low, r47.trans h.run.high⟩, rfl, rfl⟩
  have run : CheckedArrives j.p s (NilAt 2514 q v.g
      (separated j.pl v.next v.st.opcodePosition s.mem j.ctx.sigVersion)) := by
    refine from_pc h.run.pc ?_
    x86_block text 2510
    x86_norm [vm, next, sign_word (show v.next < 2 ^ 31 by omega)]
    refine ⟨reads 204 4 (by decide), store_next text ex w168 fun text => ?_⟩
    x86_block text 2510
    x86_norm [vm, tap]
    refine ⟨reads 424 8 (by decide), ?_⟩
    by_cases zero : j.pl.tap = 0
    · have other : j.ctx.sigVersion ≠ .tapscript := fun tap => mode.record.mpr tap zero
      have same : separated j.pl v.next v.st.opcodePosition s.mem j.ctx.sigVersion =
          storeLE 8 s.mem (j.pl.vm + 168#64) (word v.next) := by
        revert other
        cases j.ctx.sigVersion <;> simp [separated]
      rw [ite_eq_left (by simpa using zero), same]
      exact last _ _ _ text rfl rfl rfl rfl
    · have tap3 := mode.record.mp zero
      rw [ite_eq_right (by simpa using zero), tap3]
      rw [tap3] at own
      x86_block text 2510
      x86_norm [vm, place, tap, move_word (show v.st.opcodePosition < 2 ^ 32 by omega)]
      have field := own (j.pl.tap + 24, 4) (by simp [cells, tapWords])
      refine ⟨reads 208 4 (by decide), store_next text ex (h.user.write field.write) fun text => ?_⟩
      exact last _ _ _ text rfl rfl rfl rfl
  refine .block run fun t ⟨run, nil, mem⟩ => .done ⟨2514, 0, by decide +kernel, eq ▸ run, ?_⟩
  rw [nil, mem]
  exact done

end BtcLean.Impl.ISA.X86.Loop
