import BtcLean.Impl.ISA.RV64.ExecuteSigningAssert

/-!
  # The concrete RV64 writer-cache miss

  Checked claims:
  * The intermediate state exposes the precise acquire and its aligned read.
  * The linked hash read precedes the first probe, which misses at +148.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {s t : State}

/-- The lookup records the precise single-hart acquire and its
operand at the same memory snapshot used by the later probes. -/
structure WriterMiss (p : Permissions) (s t : State) : Prop where
  /-- The trace explicitly identifies the LR.D.AQ site and the
  subsequent type-hash and mask reads. -/
  lookup : ∃ a c, CheckedTrace p s a ∧
    a.pc = btcdRV64DoubleHashRawBase + 108 ∧ a.mem = s.mem ∧
    a.regs 10 = btcdRV64WriterAssertBase ∧
    DataAccess p.readable (reg a.regs 10) 8 ∧
    CheckedStep p a (execute (.lrDaq 5 10) 4 a) ∧
    CheckedTrace p (execute (.lrDaq 5 10) 4 a) c ∧
    c.pc = btcdRV64DoubleHashRawBase + 124 ∧ c.mem = s.mem ∧
    c.regs 6 = readLE s.mem (btcdRV64ShaDigestPointerTypeBase + 16) 4 ∧ c.regs 7 = 0 ∧
    CheckedTrace p c t
  /-- The empty first probe takes the branch at +148. -/
  pc : t.pc = btcdRV64DoubleHashRawBase + 148
  /-- All reads occur before any runtime changes. -/
  mem : t.mem = s.mem
  /-- The stack and goroutine are unchanged. -/
  caller : t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27
  /-- The first key is zero and both argument descriptors are live. -/
  args : t.regs 9 = 0 ∧ t.regs 10 = btcdRV64WriterAssertBase ∧
    t.regs 11 = btcdRV64ShaDigestPointerTypeBase

/-- The explicit acquire and the surrounding traces form one checked path. -/
theorem WriterMiss.trace (miss : WriterMiss p s t) : CheckedTrace p s t := by
  obtain ⟨_, _, first, _, _, _, _, step, mid, _, _, _, _, last⟩ := miss.lookup
  exact ((first.tail step).trans mid).trans last

/-- The initial empty assertion cache leads to the first miss, reading
the digest's actual type hash from the installed interface table. -/
theorem driverLookup
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw s.mem)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (pc : s.pc = btcdRV64DoubleHashRawBase + 100)
    (desc : DataAccess p.readable btcdRV64WriterAssertBase 8)
    (info : DataAccess p.readable (btcdRV64HashITabBase + 16) 4)
    (base : DataAccess p.readable btcdRV64EmptyAssertCache 8)
    (slot : DataAccess p.readable (btcdRV64EmptyAssertCache + 8) 8)
    (cache : readLE s.mem btcdRV64WriterAssertBase 8 = btcdRV64EmptyAssertCache)
    (hash : readLE s.mem (btcdRV64HashITabBase + 16) 4 =
      readLE s.mem (btcdRV64ShaDigestPointerTypeBase + 16) 4)
    (mask : readLE s.mem btcdRV64EmptyAssertCache 8 = 0)
    (empty : readLE s.mem (btcdRV64EmptyAssertCache + 8) 8 = 0) :
    ∃ t, WriterMiss p s t := by
  obtain ⟨a, first, site, arg, sp, g, mem⟩ := driverAssertion (r := s.regs) mapped ex
  rw [← pc] at first
  obtain ⟨_, step, effect⟩ := driverAcquire (m := a.mem) (mem.symm ▸ mapped) ex arg desc
  rw [← site] at step effect
  conv at effect => rhs; rw [mem, cache]
  let b := execute (.lrDaq 5 10) 4 a
  have bpc : b.pc = btcdRV64DoubleHashRawBase + 112 := by rw [show b = _ from effect]
  have bm : b.mem = s.mem := by rw [show b = _ from effect]
  have ptr : b.regs 5 = btcdRV64EmptyAssertCache := by rw [show b = _ from effect]; rfl
  obtain ⟨c, mid, next, value, zero, table, x10, top, thread, out⟩ :=
    driverMask (m := b.mem) (bm.symm ▸ mapped) ex info base ptr
  rw [← bpc] at mid
  rw [bm, hash] at value
  rw [bm, mask] at zero
  have cm := out.trans bm
  obtain ⟨t, path, exit, nil, target, descriptor, stack, gor, final⟩ :=
    driverProbe (m := c.mem) (cm.symm ▸ mapped) ex slot (by rw [cm, empty]) table zero
  rw [← next] at path
  have access : DataAccess p.readable (reg a.regs 10) 8 := by
    change DataAccess p.readable (a.regs 10) 8
    rw [arg]
    exact desc
  refine ⟨t, ⟨a, c, first, site, mem, arg, access, step, mid, next, cm, value, zero, path⟩,
    exit, final.trans cm, ⟨stack.trans (top.trans ?_), gor.trans (thread.trans ?_)⟩,
    nil, descriptor.trans (x10.trans ?_), target⟩
  all_goals rw [show b = _ from effect]
  exacts [sp, g, arg]

end BtcLean.Impl.ISA.RV64.Execute
