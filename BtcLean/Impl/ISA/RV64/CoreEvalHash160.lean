import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalHash160Code

/-!
  # The digests of HASH160 on RV64

  Both contexts and the inner digest are slots of the frame.

  Checked claims:
  * `hash160Digest`: the block of the result ends up with the HASH160 of the
    top element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- SHA-256 and RIPEMD-160 run one after the other. -/
theorem hash160Digest : DigestRuns .hash160 := by
  intro p H lib S base start cell old out b E mine k n room cap last bytes rows row u post code
    fixed h site at_ next
  have linked {k rows b w bytes} {m : Memory}
      (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes) :=
    fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨u1, path1, clear, call1, hold1, regs1, obj1⟩ := hash160Start (linked h) room' hold
  refine .code path1 ((h.keep fixed clear (by decide)).construct code fixed call1 (by decide) obj1
    (by decide) fun v1 at1 h1 init _ => ?_)
  have regs1 := regs1.back at1 (by simp [saved])
  simp only [Regs, List.forall_mem_cons] at regs1
  obtain ⟨ctx, head, -⟩ := regs1
  obtain ⟨header, -, few, source, -, short⟩ := h1.1.top fixed
  obtain ⟨u2, path2, call2, hold2, ctx2, obj2, src2, count2⟩ := hash160Write (linked h1)
    (hold1.back at1) ctx (head.trans at_) source (place_even h1.1.even rows) header.first
    header.last
  rw [← at1.pc] at path2
  refine .code path2 (Digesting.writeTop code fixed (call2.mem.symm ▸ h1) call2 (by decide) obj2
    (by decide) src2 count2 (call2.mem.symm ▸ init) fun v2 at2 h2 held _ => ?_)
  have end2 := h2.2.1.last
  rw [h2.2.2, BitVec.add_assoc] at end2
  obtain ⟨u3, path3, call3, hold3, regs3, obj3, dst3⟩ := hash160Finalize (linked h2) room'
    (hold2.back at2) ((at2.kept 8 (by simp [saved])).trans ctx2) h2.2.1.first end2
  rw [← at2.pc] at path3
  refine .code path3 (Digesting.finalizeSlot code fixed (call3.mem.symm ▸ h2) call3 (by decide) obj3
    (by decide) dst3 (by decide) (by decide) (call3.mem.symm ▸ held) fun v3 at3 h3 inner => ?_)
  have regs3 := regs3.back at3 (by simp [saved])
  simp only [Regs, List.forall_mem_cons] at regs3
  obtain ⟨src, dst, -⟩ := regs3
  obtain ⟨u4, path4, call4, hold4, regs4, obj4⟩ := hash160Second (linked h3) (hold3.back at3)
  rw [← at3.pc] at path4
  refine .code path4 (Digesting.construct code fixed (call4.mem.symm ▸ h3) call4 (by decide) obj4
    (by decide) fun v4 at4 h4 init keep4 => ?_)
  have regs4 := regs4.back at4 (by simp [saved])
  simp only [Regs, List.forall_mem_cons] at regs4
  obtain ⟨ctx4, src4, dst4, -⟩ := regs4
  have buffer : Clear (spots E.sp [(18446744073709547520#64, 4096),
      (1152#64, (Hasher.short .ripemd160).size)]) (E.sp + 1560#64) 32 :=
    Clear.apart (r := (E.sp + 1560#64, 32)) fun q mem =>
      spots_apart (zs := [(1560#64, 32)]) (by decide) q mem _ (List.mem_singleton_self _)
  rw [call4.mem] at keep4
  obtain ⟨u5, path5, call5, hold5, dst5, obj5, src5, count5⟩ :=
    hash160Feed (linked h4) (hold4.back at4)
  rw [← at4.pc] at path5
  refine .code path5 (Digesting.write (msg := Hasher.sha256.digest row.bytes) code fixed
    (call5.mem.symm ▸ h4) call5 (by decide)
    (obj5.trans ctx4) (by decide) (src5.trans (src4.trans src)) count5 (by decide)
    (room'.span _ _ (by decide))
    (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (1560#64, 32))
      (by decide)).reads
    (SlotsApart.spots (r := (1152#64, 96)) (s := (1560#64, 32)) (by decide)).reads
    (call5.mem.symm ▸ init) (by rw [call5.mem]; exact (keep4.argument buffer).trans inner)
    fun v5 at5 h5 held r10 => ?_)
  obtain ⟨u6, path6, call6, hold6, obj6, dst6⟩ := hash160Last (linked h5) (hold5.back at5)
  rw [← at5.pc] at path6
  refine .code path6 (Digesting.finalize code fixed (call6.mem.symm ▸ h5) call6 (by decide)
    (obj6.trans r10) (by decide)
    (dst6.trans ((at5.kept 25 (by simp [saved])).trans (dst5.trans (dst4.trans dst)))) rfl
    (call6.mem.symm ▸ held) fun v6 at6 h6 => ?_)
  obtain ⟨u7, path7, site7, mem7⟩ := hash160Done (linked h6) (hold6.back at6)
  rw [← at6.pc] at path7
  exact .code path7 (next u7 site7 (by rw [mem7]; exact h6))

end BtcLean.Impl.ISA.RV64.CoreEval
