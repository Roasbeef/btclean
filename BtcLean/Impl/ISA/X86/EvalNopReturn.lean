import BtcLean.Impl.ISA.X86.EvalNopStart
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # Returning after OP_0 and OP_NOPs in x86-64 EvalScript

  OP_0 makes the sole allocation. At the final position increment
  the cursor equals the stored end pointer and no conditional is
  open, so the existing success epilogue applies.

  Checked claims:
  * With up to 201 OP_NOPs after OP_0, EvalScript returns true
    with the same empty item and the caller registers restored.
  * This singleton stack agrees with the base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

open Numeric (LiveExit Effects sameClear)

/-- A position increment followed by the success report preserves
all other caller reads in a singleton loop. -/
theorem ItemFrame.effects {holds : Memory → Prop}
    (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh out) :
    Effects live r low sp err m (reportSuccess (increment out sp) err) := by
  intro a k region below parent header
  apply sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have away := parent.field i 1 fits
  have same := frame.prior _ _
    ⟨region.field i 1 fits, below.field i 1 fits, header.field i 1 fits⟩ away
  have eq : readLE (increment out sp) (a + BitVec.ofNat 64 i) 1 =
      readLE (pending err (r 9) m) (a + BitVec.ofNat 64 i) 1 :=
    ((away.storeField 108 4 (by decide)).read_store _ _).trans same
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The linked interpreter returns true after OP_0 and at most 201
OP_NOPs, leaving one empty item with just one 24-byte allocation. -/
theorem returns_zeroNops (bound : n ≤ 201)
    (prog : Program p m base sp fs err canary ret r data stop (0 :: List.replicate n 97))
    (off : (r 2).truncate 32 &&& 64 = 0)
    (reserved : LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (separate : Eval.Outside err (r 9) (r 7) 24)
    (inputs : NopInputs p live m r base low sp err data
      (0 :: List.replicate n 97 : List UInt8).length)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ before after fresh,
      Via p live response (base + 1094) low fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Success p live r m low sp fs err ret fresh after := by
  have length : (0 :: List.replicate n 97 : List UInt8).length = n + 1 := by simp
  obtain ⟨t, fresh, via, alloc, site⟩ :=
    startNops (f := f) prog (by omega) off reserved env empty separate inputs.reader runtime
  obtain ⟨⟨pc, regs, flags, out, seg⟩, run, addr, tls, ⟨top, bp, _⟩, frame, cursor, _⟩ :=
    site.loop prog reserved env inputs alloc bound
  dsimp only at addr tls top bp frame cursor
  subst pc seg
  have final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8 := by
    rw [cursor, frame.last, ← length, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨before, after, path, dec, step, addr, thread, restored, success, done⟩ :=
    returns_balanced (f := flags) frame.exit top bp final frame.depth
  obtain ⟨main, emptyItem⟩ := clearStack reserved alloc frame.header frame.item
  refine ⟨before, after, fresh, via.append (run.trans path), dec, step, addr, thread,
    restored, success, alloc, ?_⟩
  rw [done]
  exact ⟨main, emptyItem, frame.toItem.effects⟩

/-- The returned singleton stack agrees with the base evaluator
on OP_0 and at most 201 OP_NOPs for any flags and checker. -/
theorem Success.refinesNops (ok : Success p live r m low sp fs err ret fresh t)
    (flags : Script.Flags) (checker : Script.SignatureChecker) (bound : n ≤ 201) :
    Script.eval flags .base checker 0 (0 :: List.replicate n 97) [] = .ok [[]] ∧
      Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh 0 0 [] := by
  obtain ⟨_, _, _, _, _, header, item, _⟩ := ok
  exact ⟨Spend.eval_zeroNops flags checker bound, header, item⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
