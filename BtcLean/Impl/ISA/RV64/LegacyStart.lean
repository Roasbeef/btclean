import BtcLean.Impl.ISA.RV64.ExecuteSigningSave
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect
import BtcLean.Impl.ISA.RV64.LegacyFilter

/-!
  # The start of RV64 calcSignatureHash

  The routine saves its arguments and compares the signed index with the
  number of outputs. In the ordinary case it then removes the separators from
  the script code.

  Checked claims:
  * The saved words survive every later write to the frame.
  * The comparison finds exactly the exceptional SIGHASH_SINGLE case.
  * After the filter the script without separators lies in bytes that belong
    to the caller or in a new buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s : State}

/-- The registers at the entry. -/
structure Entry (c : Call) (code : List UInt8) (method : UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64CalcSignatureHashBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 240
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The script slice. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap
  /-- The hash type. -/
  kind : s.regs 13 = method.toBitVec.zeroExtend 64
  /-- The transaction. -/
  tx : s.regs 14 = c.tx
  /-- The signed input. -/
  index : s.regs 15 = word c.index

/-- The saved words of the frame. -/
structure Slots (c : Call) (method : UInt8) (m : Memory) : Prop where
  /-- The return link. -/
  link : readLE m c.sp 8 = c.back
  /-- The base type of the hash type. -/
  mode : readLE m (c.sp + 52) 4 = method.toBitVec.zeroExtend 64 &&& 31
  /-- The hash type. -/
  kind : readLE m (c.sp + 272) 4 = method.toBitVec.zeroExtend 64
  /-- The transaction. -/
  tx : readLE m (c.sp + 280) 8 = c.tx
  /-- The signed input. -/
  index : readLE m (c.sp + 288) 8 = word c.index

/-- No later step writes a saved word. -/
def Call.Quiet (c : Call) (m heap : Memory) : Prop :=
  ∀ i < 296, i < 8 ∨ 48 ≤ i ∧ i < 56 ∨ 240 ≤ i → heap (c.sp + word i) = m (c.sp + word i)

/-- Two steps in a row. -/
theorem Call.Quiet.trans {out : Memory} (h : c.Quiet m heap) (k : c.Quiet heap out) :
    c.Quiet m out := fun i hi off => (k i hi off).trans (h i hi off)

/-- A step that changes only the inner part of the frame. -/
theorem Call.quiet_inner (h : Changes [(c.sp + 56, 184)] m heap) : c.Quiet m heap := by
  intro i hi off
  refine h _ fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have bound := c.sp.isLt
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

/-- The saved words survive a quiet step. -/
theorem Slots.after (h : Slots c method m) (same : c.Quiet m heap) : Slots c method heap := by
  have field (off n : Nat) (fits : off + n ≤ 296)
      (saved : off + n ≤ 8 ∨ 48 ≤ off ∧ off + n ≤ 56 ∨ 240 ≤ off) :
      readLE heap (c.sp + BitVec.ofNat 64 off) n = readLE m (c.sp + BitVec.ofNat 64 off) n := by
    refine Spend.read_same (a := c.sp + BitVec.ofNat 64 off) (size := n) (off := 0) ?_ (by simp)
      |> fun h => by simpa [word] using h
    intro b hb
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact same (off + b) (by omega) (by omega)
  exact ⟨by simpa using (field 0 8 (by decide) (by decide)).trans (by simpa using h.link),
    (field 52 4 (by decide) (by decide)).trans h.mode,
    (field 272 4 (by decide) (by decide)).trans h.kind,
    (field 280 8 (by decide) (by decide)).trans h.tx,
    (field 288 8 (by decide) (by decide)).trans h.index⟩

/-- A four-byte store and load keep the low half of a word. -/
theorem read_four (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = v &&& 0xffffffff := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  bv_decide

/-- The prologue establishes the saved words. -/
theorem Entry.slots (entry : Entry c code method s) :
    Slots c method (signingSaved s.mem c.sp s.regs) := by
  have first : readLE (signingSaved s.mem c.sp s.regs) (c.sp + 0) 8 = c.back := by
    unfold signingSaved
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.back
  rw [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at first
  refine ⟨first, ?_, ?_, ?_, ?_⟩ <;> unfold signingSaved
  · rw [read_four, entry.kind]
    bv_decide
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [read_four, entry.kind]
    bv_decide
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.tx
  repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact (Scan.read_eight _ _ _).trans entry.index

/-- A write to the frame and the argument slots keeps the facts of the call. -/
theorem Frame.calm (frame : Frame p H S c size) (writes : Scan.Framed m heap c.sp 296)
    (link : ∀ i < 8, heap (c.sp + word (240 + i)) = m (c.sp + word (240 + i))) :
    Calm H S c 0 m heap := by
  refine .stack frame.records (fun x off => ?_) link
  refine Changes.framed writes (List.mem_singleton_self (c.sp, 296)) x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have away := frame.off_high (off := 0) (n := 296) off (by decide)
  rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away

/-- The prologue spares the slot of the caller's link. -/
private theorem saved_link {r : Nat → Word} {sp : Word} {i : Nat} (hi : i < 8) :
    signingSaved m sp r (sp + word (240 + i)) = m (sp + word (240 + i)) := by
  have spare (off n : Nat) (away : off + n ≤ 240 ∨ 248 ≤ off) (fits : off + n ≤ 296)
      (m : Memory) (v : Word) : storeLE n m (sp + BitVec.ofNat 64 off) v (sp + word (240 + i)) =
        m (sp + word (240 + i)) := by
    unfold storeLE
    refine ite_eq_right ?_
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold signingSaved
  refine (spare 52 4 (by decide) (by decide) _ _).trans ?_
  refine (spare 288 8 (by decide) (by decide) _ _).trans ?_
  refine (spare 280 8 (by decide) (by decide) _ _).trans ?_
  refine (spare 272 4 (by decide) (by decide) _ _).trans ?_
  refine (spare 248 8 (by decide) (by decide) _ _).trans ?_
  exact spare 0 8 (by decide) (by decide) _ _

/-- The number of inputs and outputs is small. -/
theorem Env.counts (env : Env p H S c code m) :
    Spend.TxRead.count m (c.tx + 8) ≤ 2 ^ 61 ∧ Spend.TxRead.count m (c.tx + 32) ≤ 2 ^ 61 := by
  have ins := env.tx.ins.1
  have outs := env.tx.outs.1
  omega

/-- The state after the prologue and the comparison. The exceptional case goes
to the first allocation, and the ordinary case to the separator filter. -/
structure Begun (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (code : List UInt8)
    (method : UInt8) (m : Memory) (t : State) : Prop where
  /-- The next instruction. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase +
    (if isSingle method.toUInt32 = true ∧ Spend.TxRead.count m (c.tx + 32) ≤ c.index then 84
      else 116)
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The script slice. -/
  slice : t.regs 10 = c.src ∧ t.regs 11 = word code.length ∧ t.regs 12 = word c.cap
  /-- The saved words. -/
  slots : Slots c method t.mem
  /-- The prologue writes only the frame. -/
  calm : Calm H S c 0 m t.mem

/-- The prologue and the comparison. -/
theorem Entry.begin (entry : Entry c code method s) (env : Env p H S c code s.mem)
    (frame : Frame p H S c code.length) (valid : c.index < Spend.TxRead.count s.mem (c.tx + 8)) :
    CheckedArrives p s (Begun p H S c code method s.mem) := by
  have deep := frame.deep
  have few := env.counts
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have text := frame.code _ main
  have write : Span p.writable c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) frame.write (by decide)
  have safe := Deletion.codeApart write text.2
  have top := write.1
  obtain ⟨a, save, pc, sp, g, mem, mode, x10, x11, x12, x14, x15⟩ :=
    signingSave (r := s.regs) (env.loaded _ main).2 text safe write frame.aligned entry.stack
      (by rw [entry.thread]; exact ⟨frame.guard, env.guard.mono fun _ h => h.read⟩)
      (by
        have bound := env.bound
        have area := c.sp.isLt
        rw [entry.thread, entry.stack, BitVec.add_assoc]
        simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.toNat_add, BitVec.reduceToNat]
        omega)
  rw [← entry.pc] at save
  have calm : Calm H S c 0 s.mem a.mem := by
    rw [mem]
    exact frame.calm signingSaved_frame fun i hi => saved_link hi
  have later := env.after frame calm
  have outs := calm.read (a := c.tx + BitVec.ofNat 64 40) (n := 8)
    (env.tx.header.field 40 8 (by decide))
  obtain ⟨t, test, tpc, tsp, tg, tm, t10, t11, t12⟩ :=
    signingSelect (r := a.regs) (method := method) (i := c.index)
      (count := Spend.TxRead.count s.mem (c.tx + 32)) (later.loaded _ main).2 text
      (by rw [mode, entry.kind])
      (by
        rw [x14, entry.tx]
        refine ⟨?_, (env.tx.header.field 40 8 (by decide)).mono fun _ h => h.read⟩
        have even := env.lined.header
        simp only [BitVec.toNat_add, BitVec.reduceToNat]
        omega)
      (by
        rw [x14, entry.tx]
        refine outs.trans ?_
        rw [Spend.TxRead.count, BitVec.add_assoc, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl)
      (x15.trans entry.index) (by omega) (by omega)
  rw [← pc] at test
  exact ⟨t, save.trans test, tpc, tsp.trans sp, tg.trans (g.trans entry.thread),
    ⟨t10.trans (x10.trans entry.slice.1), t11.trans (x11.trans entry.slice.2.1),
      t12.trans (x12.trans entry.slice.2.2)⟩, by rw [tm, mem]; exact entry.slots,
    by rw [tm]; exact calm⟩

/-- A free byte lies outside the stack area. -/
theorem Env.free_off (env : Env p H S c code m) (frame : Frame p H S c size)
    (free : ¬H.live m x) : c.Off S x := by
  unfold Call.Off
  by_contra! inside
  have used := (env.below frame (Nat.le_refl _) (Nat.le_refl _)).2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at used
  exact free used.live

/-- The state after the separator filter. -/
structure Filtered (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call)
    (code : List UInt8) (method : UInt8) (m : Memory) (t : State) : Prop where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase + 124
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The length of the result. -/
  len : t.regs 11 = word (removeCodeSeparators code).length
  /-- The bytes of the result. -/
  bytes : Stored (t.regs 10) (removeCodeSeparators code) t.mem
  /-- The result is not longer than the script. -/
  short : (removeCodeSeparators code).length ≤ code.length
  /-- The result stays in place during the rest of the call. -/
  own : Span (Input p H S c t.mem) (t.regs 10) (removeCodeSeparators code).length
  /-- The saved words. -/
  slots : Slots c method t.mem
  /-- At most one buffer as large as the script was taken from the heap. -/
  calm : Calm H S c (H.charge code.length) m t.mem

/-- The separator filter runs to its return. -/
theorem Begun.filter (begun : Begun p H S c code method m s) (env : Env p H S c code m)
    (frame : Frame p H S c code.length) (parses : Parses code)
    (ordinary : ¬(isSingle method.toUInt32 = true ∧
      Spend.TxRead.count m (c.tx + 32) ≤ c.index))
    (room : H.charge code.length ≤ H.room m) (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (Filtered p H S c code method m) s := by
  have deep := frame.deep
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have pc := begun.pc
  rw [ite_eq_right ordinary] at pc
  have live := env.after frame begun.calm
  have call := callStrip (r := s.regs) (live.loaded _ main).2 (frame.code _ main)
  rw [← pc] at call
  refine Served.block call fun u ⟨upc, link, sp, g, mem, x10, x11, x12, x13⟩ => ?_
  have quiet : Calm H S c 0 m u.mem := by rw [mem]; exact begun.calm
  have here := env.after frame quiet
  have enough : H.charge code.length ≤ H.room u.mem := by
    have := quiet.grown.room
    omega
  have entry := here.filter_entry frame (s := u) rfl upc link (sp.trans begun.stack)
    (g.trans begun.thread) ⟨x10.trans begun.slice.1, x11.trans begun.slice.2.1,
      x12.trans begun.slice.2.2⟩ x13
  refine (Separators.removeSeparators_run entry parses (here.filter_frame frame)
    (here.filter_owned frame enough) moves alloc).mono fun t done => ?_
  have base : c.filter.sp = c.sp - word 192 := rfl
  have spared {x : Word} (safe : H.Safe c.sp u.mem x)
      (off : 296 ≤ (x - (c.sp - word 296)).toNat ∧ 25 ≤ (x - (c.sp + word 8)).toNat) :
      t.mem x = u.mem x := by
    refine done.kept x (safe.deeper (by rw [base, below_nat (by omega)]; omega)) ?_
    refine ⟨?_, ?_⟩
    · rw [base, BitVec.sub_sub]
      exact off.1
    rw [base]
    convert off.2 using 3
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have still : c.Quiet u.mem t.mem := by
    intro i hi off
    refine spared (here.area.2 i hi) ?_
    have bound := c.sp.isLt
    have top := (frame.high (off := 0) (n := 296) frame.write (by decide)).1
    rw [show c.sp + word 0 = c.sp from BitVec.add_zero _] at top
    constructor
    · rw [BitVec.toNat_sub, below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have step : Calm H S c (H.charge code.length) u.mem t.mem := by
    refine ⟨done.grown, fun x safe off => spared safe ⟨?_, ?_⟩,
      fun i hi => still _ (by omega) (by omega)⟩
    · exact frame.off_low off (by omega) (by decide)
    exact frame.off_high (off := 8) (n := 25) off (by decide)
  have later := here.after frame step
  refine {
    pc := done.pc
    stack := done.stack.trans (BitVec.sub_add_cancel _ _)
    thread := done.thread
    len := done.len
    bytes := done.bytes
    short := done.short
    own := ?_
    slots := by
      have slots := begun.slots
      rw [← mem] at slots
      exact slots.after still
    calm := by simpa using quiet.trans step }
  rcases Nat.lt_or_eq_of_le done.short with lt | eq
  · obtain ⟨_, read, _, fresh⟩ := done.fresh lt
    refine ⟨by have := read.1; have := done.short; omega, fun i hi => ?_⟩
    have inside : i < code.length := hi.trans lt
    obtain ⟨free, used⟩ := fresh i inside
    exact ⟨read.2 i inside, here.free_off frame free, GoHeap.fresh_safe here.whole free used⟩
  rw [(done.same eq).1, eq]
  exact later.script

end BtcLean.Impl.ISA.RV64.Legacy
