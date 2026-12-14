import BtcLean.Impl.ISA.RV64.ExecuteRipemdInitial

/-!
  # The checked RV64 call to the RIPEMD-160 Write method

  Checked claims:
  * Execution from the wrapper entry reaches the actual Write entry.
  * The call passes the initialized receiver and the original slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The checked guard, spills, output and receiver clears and final IV
stores lead to the linked Write call with the same message slice. -/
theorem invokeWrite {s : State}
    (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 s.mem)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (stack : s.regs 2 = sp + 168) (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 128).toNat)
    (pc : s.pc = btcdRV64Ripemd160Base) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdRV64RipemdWriteBase ∧
      t.regs 1 = btcdRV64Ripemd160Base + 254 ∧ t.regs 2 = sp ∧ t.regs 27 = s.regs 27 ∧
      t.regs 10 = sp + 64 ∧ t.regs 11 = s.regs 10 ∧ t.regs 12 = s.regs 11 ∧
      t.regs 13 = s.regs 12 ∧ t.mem = beforeWrite s.mem sp (s.regs 1) (s.regs 10) ∧
      Ripemd.Initial t.mem (t.regs 10) := by
  obtain ⟨a, start, first, top, tls, area, ptr, len, cap, spills⟩ :=
    ripemdEnter mapped ex safe write aligned stack guard room
  rw [← pc] at start
  obtain ⟨b, clear, ready, regs, zero⟩ :=
    ripemdClear (CheckedTrace.mapped start mapped ex.2) ex safe write aligned area
  rw [← first] at clear
  have path := start.trans clear
  obtain ⟨v, buffer, next, vp, vg, obj, src, size, room', blank⟩ :=
    ripemdBuffer (r := b.regs) (CheckedTrace.mapped path mapped ex.2) ex safe write aligned
      (by rw [regs, top])
  rw [← ready] at buffer
  have initialized := path.trans buffer
  obtain ⟨t, call, enter, link, tp, tg, ctx, arg, n, k, mem⟩ :=
    ripemdWrite (CheckedTrace.mapped initialized mapped ex.2) ex safe write aligned vp obj
  rw [← next] at call
  rw [regs] at src size room' vg
  refine ⟨t, initialized.trans call, enter, link, tp, tg.trans (vg.trans tls), ctx,
    arg.trans (src.trans ptr), n.trans (size.trans len), k.trans (room'.trans cap), ?_, ?_⟩
  · rw [mem, blank, zero, spills]
    rfl
  rw [mem, ctx]
  exact ripemdInitial _ _

end BtcLean.Impl.ISA.RV64.Execute
