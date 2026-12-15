import BtcLean.Impl.ISA.X86.ExecutePatternReserve

/-!
  # All signature length branches reach makeslice

  Checked claims:
  * The checked pushEncoding prologue and signed comparisons lead to
    the byte-slice allocator with length zero and exactly enough capacity
    for the encoded signature.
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

/-- Computing capacity by the assembly path gives the exact length of
the independent Script push encoding. -/
theorem patternCapacity_eq {bytes : List UInt8} (bound : bytes.length ≤ 520) :
    patternCapacity bytes.length = word (Script.pushEncoding bytes).length := by
  rw [Spend.signaturePush_length bound, Nat.add_comm, patternCapacity, word, word, BitVec.ofNat_add]
  split_ifs <;> rfl

/-- The requested capacity and CALL link are the last two stores
after saving the caller BP and the signature slice. -/
def patternRequest (m : Memory) (sp : Word) (r : Nat → Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 (patternSaved m sp r) (sp + 56) (patternCapacity n))
    sp (patternLink n)

/-- All three possible encoding requests occupy the same bounded frame. -/
theorem patternRequest_frame (m : Memory) (sp : Word) (r : Nat → Word) (n : Nat) :
    Framed m (patternRequest m sp r n) sp 120 := by
  intro a k gap
  have low : DisjointRead sp 8 a k := by simpa using gap.storeField 0 8 (by decide)
  erw [patternRequest, low.read_store, (gap.storeField 56 8 (by decide)).read_store,
    patternSaved, (gap.storeField 104 8 (by decide)).read_store,
    (gap.storeField 112 8 (by decide)).read_store, (gap.storeField 88 8 (by decide)).read_store]

/-- The actual count controls the checked call to makeslice with
the linked byte descriptor and a capacity equal to the encoded size. -/
theorem patternAllocate {bytes : List UInt8}
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable sp 120)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 96).toNat)
    (pc : s.pc = btcdAMD64PushEncodingBase)
    (top : s.regs 4 = sp + 96) (len : s.regs 3 = word bytes.length)
    (limit : bytes.length ≤ 520) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64MakeSliceBase ∧
      t.regs 0 = btcdAMD64ByteTypeBase ∧ t.regs 3 = 0 ∧
      t.regs 1 = word (Script.pushEncoding bytes).length ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 88 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.mem = patternRequest s.mem sp s.regs bytes.length := by
  obtain ⟨_, u, start, next, mem, count, stack, bp, g, seg, lo, hi⟩ :=
    patternSave (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at start
  have run := Eval.preserve start mapped ex
  obtain ⟨_, v, choose, site, regs, tls, same⟩ :=
    patternSelect (f := u.flags) (fs := u.fsBase) run ex (count.trans len) limit
  rw [← next] at choose
  obtain ⟨_, t, call, done, addr, bx, cx, rsp, saved, thread, fs, zl, zh, heap⟩ :=
    patternReserve (f := v.flags) (fs := v.fsBase) (r := v.regs) (same.symm ▸ run)
      ex write (regs.symm ▸ stack) (regs.symm ▸ count.trans len)
  rw [← site] at call
  rw [same, mem] at heap
  rw [regs] at saved thread zl zh
  exact ⟨t, (start.trans choose).trans call, done, addr, bx, cx.trans (patternCapacity_eq limit),
    rsp, saved.trans bp, thread.trans g, fs.trans (tls.trans seg), zl.trans lo, zh.trans hi, heap⟩

end BtcLean.Impl.ISA.X86.Execute
