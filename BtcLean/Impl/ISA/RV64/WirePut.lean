import BtcLean.Impl.ISA.RV64.ExecuteWireTagBack
import BtcLean.Impl.ISA.RV64.ExecuteWireTagBytes
import BtcLean.Impl.ISA.RV64.ExecuteWireTagPut
import BtcLean.Impl.ISA.RV64.WireBench
import BtcLean.Impl.ISA.RV64.WireGate
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The little-endian PutUint32 on RV64

  The method stores one 32-bit word into a slice of four bytes.

  Checked claims:
  * Every run stores the four bytes in wire order and returns. The slice may
    have any alignment.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {top : Nat} {s : State} {m : Memory} {sp b : Word}

private theorem stores (link ptr : Word) : Changes (zone sp 8 16) m (putSaved m sp link ptr) := by
  unfold putSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem saved (link ptr : Word) : readLE (putSaved m sp link ptr) sp 8 = link := by
  have h : readLE (putSaved m sp link ptr) (sp + 0) 8 = link := by
    dsimp only [putSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

/-- Every run from the call in the fast encoder stores the word and returns. -/
theorem put_run {v : UInt32} (line : Line p H S top msg s.mem)
    (pc : s.pc = btcdRV64PutUint32Base) (link : s.regs 1 = btcdRV64BinaryFastBase + 1288)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (deep : 8 < S.depth) (fits : 24 ≤ top)
    (code : Linked p S.I S.start (btcdRV64PutUint32Base, btcdRV64PutUint32))
    (order : s.regs 10 = btcdRV64ZeroBase) (ptr : s.regs 11 = b) (len : s.regs 12 = 4)
    (value : (s.regs 14).truncate 32 = v.toBitVec)
    (buf : GoOwned p H (S.area top) S.I b 4 s.mem) (gap : DisjointRead b 4 S.d 120) :
    Served p lib (fun t => t.pc = btcdRV64BinaryFastBase + 1288 ∧ t.regs 2 = S.sp ∧
      t.regs 27 = S.g ∧ ShaReply.argument t.mem b 4 = Codec.encode v ∧
      ShaStream.At t.mem S.d msg ∧
      GoEffect p writerAssert H S.sp [(S.d, 120), (b, 4), (S.sp + 8, 16)] 0 s.mem t.mem) s := by
  have o := line.opens (k := 8) (n := 16) stack thread code.1 (by omega) (by omega) rfl fits
  have first := wireTagPut (r := s.regs) (code.now line.frame) code.1 (o.safe 32 (by decide))
    (o.write 32 (by decide)) o.aligned o.top o.guard o.room order len
  refine Served.block (from_pc pc first) fun t ⟨tpc, t2, t27, t11, t14, tm⟩ => ?_
  have mine : GoOwned p H ((S.push 8).area (8 + 8 + 16)) S.I b 4 s.mem :=
    buf.callee line.frame (by change 8 + (S.depth - 8) ≤ S.depth; omega)
      (by change 32 ≤ 8 + top; omega)
  have bench : Bench p H (S.push 8) 8 16 [(b, 4)] (s.regs 1) s.mem 0 msg t.mem :=
    .start o.line (fun o one => by obtain rfl := List.mem_singleton.mp one; exact mine)
      (by rw [tm]; exact stores _ _) (by rw [tm]; exact saved _ _)
  have put := wireTagBytes (r := t.regs) (v := v.toBitVec) (code.now bench.frame) code.1
    (by rw [t11, ptr]; exact fun i hi => buf.apart _ (code.2.1.2 i hi))
    (by rw [t11, ptr]; exact buf.write) (by rw [t14]; exact value)
  refine Served.block (from_pc tpc put) fun u ⟨upc, u2, u27, um⟩ => ?_
  rw [t11, ptr] at um
  have bench := bench.fill (heap := u.mem) (.head _) gap (by rw [um]; exact versionBytes_frame _ _)
  have back := wireTagBack (r := u.regs) (code.now bench.frame) code.1
    (by rw [u2, t2]; exact bench.access) (by rw [u2, t2]; exact bench.link.trans link)
  refine Served.block (from_pc upc back) fun v ⟨vpc, v2, v27, vm⟩ => .done ?_
  rw [vm]
  refine ⟨vpc, ?_, ?_, ?_, bench.sink.stream, lift_zone line.frame bench.effect (by omega)⟩
  · rw [v2, u2, t2]
    exact (S.pop 8).symm
  · rw [v27, u27, t27, thread]
  rw [um]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.Wire
