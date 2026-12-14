import BtcLean.Impl.ISA.X86.ExecuteVerifierCurrent
import BtcLean.Impl.ISA.X86.ExecuteVerifierScript
import BtcLean.Impl.ISA.X86.ExecuteVerifierBound
import BtcLean.Impl.ISA.X86.ExecuteVerifierSelect

/-!
  # Selecting the x86-64 legacy verifier fields

  Checked claims:
  * The linked script lookup and both slice bounds checks leave the
    earlier signature, key and transaction memory intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The success path selects both slices without modifying the frame.
It leaves the full signature length and reduced prefix in separate registers. -/
theorem selectFields
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (engine : UserSpan p.readable vm 176) (pair : UserSpan p.readable main 48)
    (receiver : readLE m (sp + 240#64) 8 = vm)
    (scripts : SliceAt m (vm + 128) main 2 2) (active : readLE m (vm + 152) 8 = 1)
    (script : SliceAt m (main + 24) ptr 25 25) (sep : readLE m (vm + 168) 8 = 0)
    (length : readLE m (sp + 224#64) 8 = len)
    (size : readLE m (sp + 232#64) 8 = capacity)
    (fits : (len + -1).toNat ≤ capacity.toNat) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 127, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 252 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = vm ∧ t.regs 2 = ptr ∧ t.regs 7 = 25 ∧
      t.regs 11 = 25 ∧ t.regs 6 = len ∧ t.regs 10 = len + -1 ∧ t.regs 8 = capacity) := by
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at scripts
  obtain ⟨ready, a, path, apc, atop, abp, ag, al, ah, amem, afs, ax, bx, avm, _, ai⟩ :=
    getCurrent (f := f) (fs := fs) code ex top read engine receiver scripts.2.1 active
  have text := amem.symm ▸ code
  obtain ⟨_, b, second, bpc, btop, bbp, bg, bl, bh, bmem, bfs, ba, bb, bvm, room, count,
    zero, data⟩ := selectScript (f := a.flags) (fs := a.fsBase) text ex atop avm ai
      engine pair (by rw [amem]; exact scripts.1) (by rw [amem]; exact script)
      (by rw [amem]; exact sep)
  rw [← apc] at second
  have before := bmem.trans amem
  obtain ⟨_, c, third, cpc, ctop, cbp, cg, cl, ch, cmem, cfs, ca, cb, cvm, addr, n,
    cap, actual, shorter⟩ := selectPrefix (f := b.flags) (fs := b.fsBase) (before.symm ▸ code)
      ex btop read bvm room count zero data (len := len) (by rw [before]; exact length)
  rw [← bpc] at third
  have prior := cmem.trans before
  obtain ⟨_, d, last, pc, regs, mem, seg⟩ := checkPrefix (f := c.flags) (fs := c.fsBase)
    (capacity := capacity) (prior.symm ▸ code) ex ctop read
    (by rw [prior]; exact size) (by rw [shorter]; exact fits)
  rw [← cpc] at last
  refine ⟨ready, d, ((path.trans second).trans third).trans last, pc, ?_⟩
  rw [regs]
  exact ⟨ctop, cbp.trans (bbp.trans abp), cg.trans (bg.trans ag), cl.trans (bl.trans al),
    ch.trans (bh.trans ah), mem.trans prior, seg.trans (cfs.trans (bfs.trans afs)),
    ca.trans (ba.trans ax), cb.trans (bb.trans bx), cvm, addr, n, cap, actual, shorter, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
