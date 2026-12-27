import BtcLean.Impl.ISA.RV64.LegacyBegun

/-!
  # The separator filter inside RV64 calcSignatureHash

  In the ordinary case the routine removes the separators from the script code
  before it copies the transaction.

  Checked claims:
  * After the filter the script without separators lies in bytes that belong
    to the caller or in a new buffer.
  * The saved words and the facts of the call survive the filter.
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
  /-- The result fits its capacity. -/
  full : (removeCodeSeparators code).length ≤ (t.regs 12).toNat ∧ (t.regs 12).toNat < 2 ^ 63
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
    full := ?_
    own := ?_
    slots := by
      have slots := begun.slots
      rw [← mem] at slots
      exact slots.after still
    calm := by simpa using quiet.trans step }
  · have small := frame.small
    rcases Nat.lt_or_eq_of_le done.short with lt | eq
    · rw [(done.fresh lt).1, word, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (small.trans (by decide))]
      exact ⟨done.short, small.trans (by decide)⟩
    rw [(done.same eq).2, eq, show c.filter.cap = c.cap from rfl, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (frame.room.2.trans (by decide))]
    exact frame.room
  rcases Nat.lt_or_eq_of_le done.short with lt | eq
  · obtain ⟨_, read, _, fresh⟩ := done.fresh lt
    refine ⟨by have := read.1; have := done.short; omega, fun i hi => ?_⟩
    have inside : i < code.length := hi.trans lt
    obtain ⟨free, used⟩ := fresh i inside
    exact ⟨read.2 i inside, here.free_off frame free, GoHeap.fresh_safe here.whole free used⟩
  rw [(done.same eq).1, eq]
  exact later.script

end BtcLean.Impl.ISA.RV64.Legacy
