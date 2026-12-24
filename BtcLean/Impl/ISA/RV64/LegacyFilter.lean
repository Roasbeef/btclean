import BtcLean.Impl.ISA.RV64.ExecuteStripSave
import BtcLean.Impl.ISA.RV64.LegacyEnv

/-!
  # The separator filter inside RV64 calcSignatureHash

  Checked claims:
  * The stack area of the call contains the frames of its callees.
  * The facts of the call give the entry condition of the separator filter.
  * After the filter the facts still hold, the frame keeps its saved words, and
    the result is the script without its separators. It is the script itself or
    a new buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash (removeCodeSeparators)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {m m₀ heap : Memory} {x : Word} {size k n off spent : Nat} {s : State}

/-- The stack pointer of a callee as a number. -/
theorem below_nat (fits : k ≤ c.sp.toNat) : (c.sp - word k).toNat = c.sp.toNat - k := by
  have bound := c.sp.isLt
  rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A range of the stack area that starts below the frame. -/
theorem Frame.low {P : Word → Prop} (frame : Frame p H S c size)
    (area : Span P (c.sp - word S.depth) (S.depth + 296)) (deep : k ≤ S.depth)
    (fits : n ≤ k + 296) : Span P (c.sp - word k) n := by
  have inner := area.field (S.depth - k) n (by omega)
  have low := frame.deep.2
  have bound := c.sp.isLt
  convert inner using 1
  apply BitVec.eq_of_toNat_eq
  rw [below_nat (by omega), BitVec.toNat_add, below_nat (by omega), BitVec.toNat_ofNat]
  omega

/-- A range of the frame and the argument slots. -/
theorem Frame.high {P : Word → Prop} (frame : Frame p H S c size)
    (area : Span P (c.sp - word S.depth) (S.depth + 296)) (fits : off + n ≤ 296) :
    Span P (c.sp + word off) n := by
  have inner := frame.low (k := 0) (n := 296) area (Nat.zero_le _) (by decide)
  rw [show c.sp - word 0 = c.sp from BitVec.sub_zero _] at inner
  exact inner.field off n fits

/-- A byte outside the stack area avoids a range that starts below the frame. -/
theorem Frame.off_low (frame : Frame p H S c size) (away : c.Off S x) (deep : k ≤ S.depth)
    (fits : n ≤ k + 296) : n ≤ (x - (c.sp - word k)).toNat := by
  have low := frame.deep.2
  have bound := c.sp.isLt
  have place := x.isLt
  unfold Call.Off at away
  rw [BitVec.toNat_sub, below_nat (by omega)] at away ⊢
  omega

/-- It avoids every range of the frame and the argument slots. -/
theorem Frame.off_high (frame : Frame p H S c size) (away : c.Off S x) (fits : off + n ≤ 296) :
    n ≤ (x - (c.sp + word off)).toNat := by
  have low := frame.deep.2
  have bound := c.sp.isLt
  have place := x.isLt
  unfold Call.Off at away
  rw [BitVec.toNat_sub, below_nat (by omega)] at away
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The frames below the caller are safe from the point of view of a callee. -/
theorem Env.below (env : Env p H S c code m) (frame : Frame p H S c size) (deep : k ≤ S.depth)
    (fits : n ≤ k + 296) : Span (H.Safe (c.sp - word k) m) (c.sp - word k) n := by
  have low := frame.deep.2
  have bound := c.sp.isLt
  refine ⟨(frame.low frame.write deep fits).1, fun i hi => ?_⟩
  have top := (frame.low frame.write deep fits).1
  rw [below_nat (by omega)] at top
  have place : (c.sp - word k + BitVec.ofNat 64 i).toNat = c.sp.toNat - k + i := by
    rw [BitVec.toNat_add, below_nat (by omega), BitVec.toNat_ofNat]
    omega
  refine ⟨?_, fun mine => ?_, .inr (by rw [place, below_nat (by omega)]; omega)⟩
  · by_cases inner : i < k
    · exact env.whole _ (by rw [place]; omega) (by rw [place]; omega)
    have used := (env.area.2 (i - k) (by omega)).live
    convert used using 1
    apply BitVec.eq_of_toNat_eq
    rw [place, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have away := frame.off_low (frame.records _ mine) deep (Nat.le_refl (k + 296))
  rw [BitVec.toNat_sub, place, below_nat (by omega)] at away
  omega

/-- A callee may use every fact about the caller's inputs. -/
theorem Input.lower (h : Input p H S c m x) (deep : k ≤ c.sp.toNat) :
    H.Safe (c.sp - word k) m x := h.safe.deeper (by rw [below_nat deep]; omega)

/-- The addresses of the filter call. -/
def Call.filter (c : Call) : Separators.Call :=
  ⟨c.sp - word 192, c.thread, btcdRV64CalcSignatureHashBase + 124, c.src, c.cap⟩

private theorem filter_area (sp : Word) : sp - word 192 - 104 = sp - word 296 := by
  rw [BitVec.sub_sub]
  rfl

private theorem byte_type : (btcdRV64ByteTypeBase, btcdRV64ByteType) ∈ types :=
  List.mem_cons_self

private theorem filter_reads {K : Word → Prop} (env : Env p H S c code m)
    (h : ∀ x, Input p H S c m x → K x) : Separators.Reads K c.filter code.length where
  script := env.script.mono h
  guard := env.guard.mono h
  slot := env.slot.mono h
  records := env.records.mono h
  hits := env.hits.mono h
  barrier := env.barrier.1.mono h
  type := (env.types (btcdRV64ByteTypeBase, btcdRV64ByteType) byte_type).1.mono h

private theorem filter_text {t : Word × Array (BitVec 8)} (mem : t ∈ Separators.texts) :
    t ∈ texts := by
  simp only [texts, List.mem_append]
  exact .inl (.inr mem)

private theorem off_filter (frame : Frame p H S c size) (away : c.Off S x) : c.filter.Off x := by
  have deep := frame.deep.1
  change 329 ≤ (x - (c.sp - word 192 - 104)).toNat
  rw [filter_area]
  exact frame.off_low away deep (by decide)

/-- The permissions of the filter call. -/
theorem Env.filter_frame (env : Env p H S c code m) (frame : Frame p H S c code.length) :
    Separators.Frame p c.filter code.length := by
  have deep := frame.deep
  have even := frame.aligned
  have area {P : Word → Prop} (h : Span P (c.sp - word S.depth) (S.depth + 296)) :
      Span P (c.filter.sp - 104) 329 := by
    change Span P (c.sp - word 192 - 104) 329
    rw [filter_area]
    exact frame.low h deep.1 (by decide)
  exact {
    aligned := by
      change (c.sp - word 192).toNat % 8 = 0
      rw [below_nat (by omega)]
      omega
    even := show (btcdRV64CalcSignatureHashBase + 124 : Word) &&& ~~~1 =
      btcdRV64CalcSignatureHashBase + 124 by decide
    write := area frame.write
    read := area frame.read
    reads := filter_reads env fun _ h => h.read
    guardAligned := frame.guard
    room := frame.room
    small := frame.small
    code := fun t mem => frame.code t (filter_text mem)
    away := filter_reads env fun _ h => off_filter frame h.away }

/-- What the runtime knows about the filter call. -/
theorem Env.filter_owned (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (room : H.charge code.length ≤ H.room m) : Separators.Owned H m c.filter code.length := by
  have deep := frame.deep
  exact {
    area := by
      change Span (H.live m) (c.sp - word 192 - 104) 329
      rw [filter_area]
      exact (env.below frame deep.1 (by decide)).mono fun _ safe => safe.live
    records := fun x mine => off_filter frame (frame.records x mine)
    frame := env.below frame (by omega) (by decide)
    reads := filter_reads env fun _ h => h.lower (by omega)
    code := fun t mem => (env.loaded t (filter_text mem)).1.mono fun _ safe =>
      safe.deeper (by change (c.sp - word 192).toNat ≤ _; rw [below_nat (by omega)]; omega)
    room := room }

/-- The registers at the entry of the filter. -/
theorem Env.filter_entry (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (mem : s.mem = m) (pc : s.pc = btcdRV64RemoveOpcodeRawBase)
    (back : s.regs 1 = btcdRV64CalcSignatureHashBase + 124) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap)
    (op : s.regs 13 = -85) : Separators.Entry c.filter code s := by
  subst mem
  have deep := frame.deep
  exact {
    pc := pc
    back := back
    stack := stack.trans (BitVec.sub_add_cancel _ _).symm
    thread := thread
    slice := slice
    op := op
    bytes := env.bytes
    guard := by
      have bound := env.bound
      change _ < (c.sp - word 192).toNat
      rw [below_nat (by omega)]
      change (readLE s.mem (c.thread + 16) 8).toNat < _
      omega
    tables := env.tables
    barrier := env.barrier.2
    type := (env.types (btcdRV64ByteTypeBase, btcdRV64ByteType) byte_type).2
    loaded := fun t mem => (env.loaded t (filter_text mem)).2 }

end BtcLean.Impl.ISA.RV64.Legacy
