import BtcLean.Impl.ISA.X86.ExecuteCompactPrepare

/-!
  # The measured CompactSize dispatch

  Checked claims:
  * The selected count bytes and actual writer target come from one checked call path.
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

variable {s t : State}

/-- All four saves leave reads outside the count frame unchanged. -/
theorem compactSaved_frame (m : Memory) (sp bp table obj ptr : Word) :
    Framed m (compactSaved m sp bp table obj ptr) sp 88 := by
  intro a k gap
  erw [compactSaved, (gap.storeField 80 8 (by decide)).read_store,
    (gap.storeField 56 8 (by decide)).read_store, (gap.storeField 48 8 (by decide)).read_store,
    (gap.storeField 32 8 (by decide)).read_store]

/-- The writer observes the actual count bytes from the complete frame
and receives its continuation from the selected code arm. -/
theorem compactDispatch
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf s.mem)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (write : UserSpan p.writable sp 88)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 40).toNat)
    (buf : UserSpan p.writable (s.regs 6) 8)
    (pc : s.pc = btcdAMD64WriteVarIntBufBase) (top : s.regs 4 = sp + 40)
    (len : s.regs 8 = 8) (cap : s.regs 9 = 8) (limit : (s.regs 7).toNat < 2 ^ 32)
    (table : UserSpan p.readable (s.regs 0 + 24) 8)
    (method : readLE s.mem (s.regs 0 + 24) 8 = btcdAMD64ShaWriteBase)
    (save : DisjointRead sp 88 (s.regs 0 + 24) 8)
    (payload : DisjointRead (s.regs 6) 8 (s.regs 0 + 24) 8)
    (push : UserSpan p.writable (sp - 8) 8) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64ShaWriteBase ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = sp + 32 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 0 = s.regs 3 ∧ t.regs 3 = s.regs 6 ∧ t.regs 1 = compactSize (s.regs 7) ∧
      t.regs 7 = 8 ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.mem = storeLE 8 (compactBytes
        (compactSaved s.mem sp (s.regs 5) (s.regs 0) (s.regs 3) (s.regs 6))
        (s.regs 6) (s.regs 7)) (sp - 8) (compactLink (s.regs 7)) := by
  obtain ⟨u, run, site, stack, base, thread, tls, lo, hi, iface, obj, data, value, size, mem⟩ :=
    compactPrepare mapped ex write guard room buf pc top len cap limit
  have actual : readLE u.mem (u.regs 0 + 24) 8 = btcdAMD64ShaWriteBase := by
    rw [iface, mem, compactBytes_frame _ _ _ _ _ payload,
      compactSaved_frame _ _ _ _ _ _ _ _ save, method]
  obtain ⟨_, t, step, next, sp', bp', g, fs, low, high, receiver, src, count, capacity,
      target, pushed⟩ :=
    compactCall (f := u.flags) (fs := u.fsBase) (Eval.preserve run mapped ex) ex
      (by rw [iface]; exact table) push stack actual
  rw [value, ← site] at step
  rw [value] at count
  rw [mem, value] at pushed
  exact ⟨t, run.trans step, next, sp', bp'.trans base, g.trans thread, fs.trans tls,
    low.trans lo, high.trans hi, receiver.trans obj, src.trans data, count,
    capacity.trans size, target, pushed⟩

end BtcLean.Impl.ISA.X86.Execute
